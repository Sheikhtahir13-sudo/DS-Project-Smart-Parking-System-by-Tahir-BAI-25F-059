"""
SMART PARKING SYSTEM  -  Data Structures Course Project
=======================================================
Run with:  python smart_parking_system.py      (needs Python 3.8+, tkinter only)

Every data structure below is implemented by hand and does a real job:

  LINKED LIST : the parking lot itself (each slot is a node pointing to the next)
  QUEUE (FIFO): cars waiting when the lot is full; first in line parks first
  STACK (LIFO): action history, powers the "Undo" button
  BINARY SEARCH TREE : vehicle registry, search a plate fast, shows traversals
  GRAPH       : road map (Entrance -> Zones -> Exit); BFS, DFS, Dijkstra.
                Dijkstra picks the closest zone with a free slot.
"""

import heapq
import math
import re
import time
import tkinter as tk
from collections import deque
from tkinter import filedialog, messagebox, ttk

INF = float("inf")


# =====================================================================
#  DATA STRUCTURES
# =====================================================================
class Vehicle:
    RATE_MULTIPLIER = {"Car": 1.0, "Motorcycle": 0.5, "EV": 0.8, "Truck": 2.0}

    def __init__(self, plate, vtype="Car"):
        self.plate = plate
        self.vtype = vtype
        self.entry_time = time.time()


# ---------------------------- LINKED LIST ----------------------------
class SlotNode:
    """One parking slot = one node in a singly linked list."""

    def __init__(self, slot_id, zone):
        self.slot_id = slot_id
        self.zone = zone
        self.vehicle = None
        self.next = None


class SlotList:
    """Singly linked list of parking slots."""

    def __init__(self):
        self.head = None
        self.tail = None
        self.size = 0

    def append(self, node):  # O(1) thanks to the tail pointer
        if self.head is None:
            self.head = self.tail = node
        else:
            self.tail.next = node
            self.tail = node
        self.size += 1

    def __iter__(self):  # traversal O(n)
        cur = self.head
        while cur:
            yield cur
            cur = cur.next

    def find_by_id(self, slot_id):
        return next((n for n in self if n.slot_id == slot_id), None)

    def find_by_plate(self, plate):
        return next((n for n in self if n.vehicle and n.vehicle.plate == plate), None)

    def find_free(self, zone):
        return next((n for n in self if n.zone == zone and n.vehicle is None), None)

    def remove(self, slot_id):
        """Delete a node by id (only legal if it is empty). Returns True/False."""
        prev, cur = None, self.head
        while cur:
            if cur.slot_id == slot_id:
                if cur.vehicle is not None:
                    return False
                if prev:
                    prev.next = cur.next
                else:
                    self.head = cur.next
                if cur is self.tail:
                    self.tail = prev
                self.size -= 1
                return True
            prev, cur = cur, cur.next
        return False

    def count(self, zone=None):
        return sum(1 for n in self if zone is None or n.zone == zone)

    def count_free(self, zone=None):
        return sum(1 for n in self if n.vehicle is None and (zone is None or n.zone == zone))


# ------------------------------- STACK -------------------------------
class Stack:
    def __init__(self):
        self._items = []

    def push(self, item):
        self._items.append(item)

    def pop(self):
        return self._items.pop() if self._items else None

    def peek(self):
        return self._items[-1] if self._items else None

    def clear(self):
        self._items.clear()

    def __len__(self):
        return len(self._items)

    def top_first(self):
        return list(reversed(self._items))


# ------------------------------- QUEUE -------------------------------
class Queue:
    def __init__(self):
        self._items = deque()

    def enqueue(self, v):
        self._items.append(v)

    def dequeue(self):
        return self._items.popleft() if self._items else None

    def peek(self):
        return self._items[0] if self._items else None

    def push_front(self, v):  # used by Undo to put a car back at the front
        self._items.appendleft(v)

    def remove_plate(self, plate):
        for v in self._items:
            if v.plate == plate:
                self._items.remove(v)
                return v
        return None

    def contains(self, plate):
        return any(v.plate == plate for v in self._items)

    def __len__(self):
        return len(self._items)

    def __iter__(self):
        return iter(self._items)


# --------------------------- BINARY SEARCH TREE ---------------------------
class BSTNode:
    def __init__(self, key, vehicle):
        self.key, self.vehicle = key, vehicle
        self.left = self.right = None


class BST:
    """Binary search tree keyed by license plate."""

    def __init__(self):
        self.root = None
        self.size = 0

    def insert(self, key, vehicle):
        if self.root is None:
            self.root = BSTNode(key, vehicle)
            self.size += 1
            return
        cur = self.root
        while True:
            if key == cur.key:
                cur.vehicle = vehicle
                return
            side = "left" if key < cur.key else "right"
            nxt = getattr(cur, side)
            if nxt is None:
                setattr(cur, side, BSTNode(key, vehicle))
                self.size += 1
                return
            cur = nxt

    def search(self, key):
        """Returns (found_node_or_None, list_of_keys_visited)."""
        path, cur = [], self.root
        while cur:
            path.append(cur.key)
            if key == cur.key:
                return cur, path
            cur = cur.left if key < cur.key else cur.right
        return None, path

    def delete(self, key):
        found, _ = self.search(key)
        if not found:
            return False
        self.root = self._delete(self.root, key)
        self.size -= 1
        return True

    def _delete(self, node, key):
        if node is None:
            return None
        if key < node.key:
            node.left = self._delete(node.left, key)
        elif key > node.key:
            node.right = self._delete(node.right, key)
        else:
            if node.left is None:
                return node.right
            if node.right is None:
                return node.left
            succ = node.right  # in-order successor
            while succ.left:
                succ = succ.left
            node.key, node.vehicle = succ.key, succ.vehicle
            node.right = self._delete(node.right, succ.key)
        return node

    def inorder(self):
        out = []

        def go(n):
            if n:
                go(n.left); out.append(n.key); go(n.right)
        go(self.root)
        return out

    def preorder(self):
        out = []

        def go(n):
            if n:
                out.append(n.key); go(n.left); go(n.right)
        go(self.root)
        return out

    def postorder(self):
        out = []

        def go(n):
            if n:
                go(n.left); go(n.right); out.append(n.key)
        go(self.root)
        return out

    def height(self):
        def h(n):
            return 0 if n is None else 1 + max(h(n.left), h(n.right))
        return h(self.root)


# -------------------------------- GRAPH --------------------------------
class Graph:
    """Weighted undirected graph (adjacency dictionary) with closable roads."""

    def __init__(self):
        self.adj = {}
        self.pos = {}
        self.closed = set()

    def add_node(self, name, x, y):
        self.adj.setdefault(name, {})
        self.pos[name] = (x, y)

    def add_edge(self, a, b, w):
        self.adj[a][b] = w
        self.adj[b][a] = w

    def edges(self):
        seen, out = set(), []
        for a in self.adj:
            for b, w in self.adj[a].items():
                k = frozenset((a, b))
                if k not in seen:
                    seen.add(k)
                    out.append((a, b, w))
        return out

    def is_closed(self, a, b):
        return frozenset((a, b)) in self.closed

    def toggle_road(self, a, b):
        k = frozenset((a, b))
        if k in self.closed:
            self.closed.discard(k)
            return False
        self.closed.add(k)
        return True

    def neighbors(self, n):
        return [(m, w) for m, w in sorted(self.adj[n].items()) if not self.is_closed(n, m)]

    def bfs(self, start):
        seen, order, q = {start}, [], deque([start])
        while q:
            n = q.popleft()
            order.append(n)
            for m, _ in self.neighbors(n):
                if m not in seen:
                    seen.add(m)
                    q.append(m)
        return order

    def dfs(self, start):
        seen, order, stack = set(), [], [start]
        while stack:
            n = stack.pop()
            if n in seen:
                continue
            seen.add(n)
            order.append(n)
            for m, _ in reversed(self.neighbors(n)):
                if m not in seen:
                    stack.append(m)
        return order

    def dijkstra(self, src):
        dist = {n: INF for n in self.adj}
        prev = {}
        dist[src] = 0
        heap = [(0, src)]
        while heap:
            d, n = heapq.heappop(heap)
            if d > dist[n]:
                continue
            for m, w in self.neighbors(n):
                if d + w < dist[m]:
                    dist[m] = d + w
                    prev[m] = n
                    heapq.heappush(heap, (dist[m], m))
        return dist, prev

    def shortest_path(self, src, dst):
        dist, prev = self.dijkstra(src)
        if dist[dst] == INF:
            return None, INF
        path = [dst]
        while path[-1] != src:
            path.append(prev[path[-1]])
        return path[::-1], dist[dst]


# =====================================================================
#  PARKING SYSTEM LOGIC (no GUI code here, easy to test)
# =====================================================================
class ParkingSystem:
    BASE_RATE = 1.50  # dollars per started hour

    def __init__(self):
        self.slots = SlotList()
        self.queue = Queue()
        self.history = Stack()
        self.registry = BST()
        self.graph = self._build_map()
        self.revenue = 0.0
        self.log = []
        for zone in "ABC":
            for i in range(1, 5):
                self.slots.append(SlotNode(f"{zone}{i}", zone))

    @staticmethod
    def _build_map():
        g = Graph()
        for name, x, y in [("Entrance", 70, 190), ("A", 250, 70), ("B", 250, 310),
                           ("C", 450, 190), ("Exit", 610, 190)]:
            g.add_node(name, x, y)
        for a, b, w in [("Entrance", "A", 4), ("Entrance", "B", 6), ("A", "B", 3),
                        ("A", "C", 7), ("B", "C", 2), ("C", "Exit", 3), ("B", "Exit", 8)]:
            g.add_edge(a, b, w)
        return g

    # ---------- helpers ----------
    def log_msg(self, text):
        self.log.append(f"[{time.strftime('%H:%M:%S')}] {text}")

    @staticmethod
    def clean_plate(raw):
        plate = re.sub(r"\s+", " ", raw.strip().upper())
        return plate if re.fullmatch(r"[A-Z0-9\- ]{2,10}", plate) else None

    def is_known(self, plate):
        return self.slots.find_by_plate(plate) is not None or self.queue.contains(plate)

    def best_slot(self):
        """Dijkstra from the entrance -> nearest zone that still has a free slot."""
        dist, _ = self.graph.dijkstra("Entrance")
        options = []
        for z in sorted({n.zone for n in self.slots}):
            slot = self.slots.find_free(z)
            if slot and dist.get(z, INF) < INF:
                options.append((dist[z], z, slot))
        if not options:
            return None, INF
        d, _, slot = min(options, key=lambda o: (o[0], o[1]))
        return slot, d

    def _place(self, vehicle, slot, from_queue=False):
        slot.vehicle = vehicle
        vehicle.entry_time = time.time()
        self.registry.insert(vehicle.plate, vehicle)
        self.history.push(("PARK", vehicle.plate, slot.slot_id, from_queue))

    # ---------- operations ----------
    def park(self, raw_plate, vtype="Car"):
        plate = self.clean_plate(raw_plate)
        if not plate:
            return "error", "Enter a plate with 2-10 letters, digits or dashes."
        if self.is_known(plate):
            return "error", f"{plate} is already parked or waiting in the queue."
        vehicle = Vehicle(plate, vtype)
        slot, dist = self.best_slot()
        if slot:
            self._place(vehicle, slot)
            msg = f"{plate} parked in slot {slot.slot_id} (road cost {dist})."
            self.log_msg(msg)
            return "ok", msg
        self.queue.enqueue(vehicle)
        self.history.push(("QUEUE", plate))
        msg = f"No reachable free slot. {plate} joined the queue (position {len(self.queue)})."
        self.log_msg(msg)
        return "queued", msg

    def join_queue(self, raw_plate, vtype="Car"):
        plate = self.clean_plate(raw_plate)
        if not plate:
            return "error", "Enter a plate with 2-10 letters, digits or dashes."
        if self.is_known(plate):
            return "error", f"{plate} is already parked or waiting in the queue."
        self.queue.enqueue(Vehicle(plate, vtype))
        self.history.push(("QUEUE", plate))
        msg = f"{plate} joined the queue (position {len(self.queue)})."
        self.log_msg(msg)
        return "ok", msg

    def serve_front(self):
        front = self.queue.peek()
        if front is None:
            return "error", "The queue is empty."
        slot, dist = self.best_slot()
        if not slot:
            return "error", "No free reachable slot for the car at the front."
        self.queue.dequeue()
        self._place(front, slot, from_queue=True)
        msg = f"{front.plate} left the queue and parked in {slot.slot_id}."
        self.log_msg(msg)
        return "ok", msg

    def leave_queue(self):
        v = self.queue.dequeue()
        if not v:
            return "error", "The queue is empty."
        msg = f"{v.plate} left the queue without parking."
        self.log_msg(msg)
        return "ok", msg

    def exit_vehicle(self, raw_plate, minutes=None):
        plate = self.clean_plate(raw_plate)
        if not plate:
            return "error", "Enter a valid plate first.", 0.0
        slot = self.slots.find_by_plate(plate)
        if not slot:
            return "error", f"{plate} is not parked in the lot.", 0.0
        v = slot.vehicle
        if minutes is None:
            minutes = (time.time() - v.entry_time) / 60
        hours = max(1, math.ceil(minutes / 60))
        fee = round(hours * self.BASE_RATE * Vehicle.RATE_MULTIPLIER.get(v.vtype, 1.0), 2)
        slot.vehicle = None
        self.registry.delete(plate)
        self.revenue += fee
        self.history.push(("EXIT", v, slot.slot_id, fee))
        msg = f"{plate} left slot {slot.slot_id}. Billed {hours} h = ${fee:.2f}."
        self.log_msg(msg)
        promoted = self._promote_queue()
        if promoted:
            msg += f" Next in queue ({promoted}) was parked automatically."
        return "ok", msg, fee

    def _promote_queue(self):
        status, _ = self.serve_front()
        return self.slots_last_plate() if status == "ok" else None

    def slots_last_plate(self):
        top = self.history.peek()
        return top[1] if top and top[0] == "PARK" else None

    def undo(self):
        act = self.history.pop()
        if act is None:
            return "error", "Nothing to undo."
        kind = act[0]
        if kind == "PARK":
            _, plate, slot_id, from_queue = act
            slot = self.slots.find_by_id(slot_id)
            if not slot or not slot.vehicle or slot.vehicle.plate != plate:
                return "error", f"Cannot undo parking of {plate}: state has changed."
            v, slot.vehicle = slot.vehicle, None
            self.registry.delete(plate)
            if from_queue:
                self.queue.push_front(v)
            msg = f"Undo: {plate} removed from {slot_id}" + (" and returned to the front of the queue." if from_queue else ".")
        elif kind == "EXIT":
            _, v, slot_id, fee = act
            slot = self.slots.find_by_id(slot_id)
            if not slot or slot.vehicle is not None:
                return "error", f"Cannot undo exit of {v.plate}: slot {slot_id} is no longer free."
            slot.vehicle = v
            self.registry.insert(v.plate, v)
            self.revenue -= fee
            msg = f"Undo: {v.plate} is back in {slot_id}, fee ${fee:.2f} refunded."
        else:  # QUEUE
            plate = act[1]
            if not self.queue.remove_plate(plate):
                return "error", f"Cannot undo queueing of {plate}: it is no longer waiting."
            msg = f"Undo: {plate} removed from the queue."
        self.log_msg(msg)
        return "ok", msg

    def add_slot(self, zone):
        nums = [int(n.slot_id[1:]) for n in self.slots if n.zone == zone]
        sid = f"{zone}{max(nums, default=0) + 1}"
        self.slots.append(SlotNode(sid, zone))
        self.log_msg(f"Slot {sid} added to the end of the linked list.")
        return sid

    def remove_slot(self, slot_id):
        ok = self.slots.remove(slot_id)
        if ok:
            self.log_msg(f"Slot {slot_id} removed from the linked list.")
        return ok


# =====================================================================
#  GUI
# =====================================================================
class App(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("Smart Parking System - Data Structures Project")
        self.geometry("1040x720")
        self.minsize(920, 640)
        self.sys = ParkingSystem()
        self.tree_marks = {"path": [], "found": None}
        self.graph_marks = {"order": [], "path": []}

        self.plate_var = tk.StringVar()
        self.type_var = tk.StringVar(value="Car")
        self.minutes_var = tk.StringVar()
        self.status_var = tk.StringVar(value="Welcome! Park a vehicle to begin.")

        ttk.Style(self).theme_use("clam")
        self.tabs = ttk.Notebook(self)
        self.tabs.pack(fill="both", expand=True, padx=8, pady=(8, 0))
        self._tab_dashboard()
        self._tab_linked_list()
        self._tab_queue()
        self._tab_stack()
        self._tab_tree()
        self._tab_graph()
        self._tab_log()
        self._tab_guide()
        ttk.Label(self, textvariable=self.status_var, relief="sunken", anchor="w",
                  padding=4).pack(fill="x", side="bottom")
        self.refresh_all()

    # -------------------- shared helpers --------------------
    def report(self, status, msg):
        self.status_var.set(msg)
        if status == "error":
            messagebox.showwarning("Smart Parking", msg)
        self.refresh_all()

    def _button_row(self, parent, buttons):
        row = ttk.Frame(parent)
        row.pack(fill="x", pady=4)
        for text, cmd in buttons:
            ttk.Button(row, text=text, command=cmd).pack(side="left", padx=3)
        return row

    def _readonly_text(self, parent, height=8):
        frame = ttk.Frame(parent)
        txt = tk.Text(frame, height=height, wrap="word", state="disabled", font=("Consolas", 10))
        sb = ttk.Scrollbar(frame, command=txt.yview)
        txt.configure(yscrollcommand=sb.set)
        txt.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")
        return frame, txt

    @staticmethod
    def _set_text(widget, content):
        widget.configure(state="normal")
        widget.delete("1.0", "end")
        widget.insert("end", content)
        widget.configure(state="disabled")

    # -------------------- tab 1: dashboard --------------------
    def _tab_dashboard(self):
        tab = ttk.Frame(self.tabs, padding=8)
        self.tabs.add(tab, text="Dashboard")
        form = ttk.LabelFrame(tab, text="Vehicle", padding=6)
        form.pack(fill="x")
        ttk.Label(form, text="Plate:").grid(row=0, column=0, padx=3)
        ttk.Entry(form, textvariable=self.plate_var, width=14).grid(row=0, column=1, padx=3)
        ttk.Label(form, text="Type:").grid(row=0, column=2, padx=3)
        ttk.Combobox(form, textvariable=self.type_var, values=list(Vehicle.RATE_MULTIPLIER),
                     state="readonly", width=11).grid(row=0, column=3, padx=3)
        ttk.Label(form, text="Minutes parked (optional, for exit):").grid(row=0, column=4, padx=3)
        ttk.Entry(form, textvariable=self.minutes_var, width=7).grid(row=0, column=5, padx=3)
        self._button_row(tab, [
            ("Park Vehicle", self.do_park), ("Exit Vehicle", self.do_exit),
            ("Find Vehicle", self.do_find), ("Undo Last Action", self.do_undo),
            ("Load Sample Data", self.do_sample), ("Reset System", self.do_reset)])
        self.stats_var = tk.StringVar()
        ttk.Label(tab, textvariable=self.stats_var, font=("Segoe UI", 11, "bold")).pack(anchor="w", pady=4)
        box = ttk.LabelFrame(tab, text="Parking lot (green = free, red = occupied)", padding=4)
        box.pack(fill="both", expand=True)
        self.lot_canvas = tk.Canvas(box, bg="white", highlightthickness=0)
        sb = ttk.Scrollbar(box, command=self.lot_canvas.yview)
        self.lot_canvas.configure(yscrollcommand=sb.set)
        self.lot_canvas.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")
        self.lot_canvas.bind("<Configure>", lambda e: self.draw_lot())

    def do_park(self):
        status, msg = self.sys.park(self.plate_var.get(), self.type_var.get())
        if status != "error":
            self.plate_var.set("")
        self.report(status, msg)

    def do_exit(self):
        raw = self.minutes_var.get().strip()
        minutes = None
        if raw:
            try:
                minutes = float(raw)
                if minutes < 0:
                    raise ValueError
            except ValueError:
                return self.report("error", "Minutes must be a positive number (or leave it blank).")
        status, msg, fee = self.sys.exit_vehicle(self.plate_var.get(), minutes)
        if status == "ok":
            self.plate_var.set("")
            self.minutes_var.set("")
            messagebox.showinfo("Receipt", msg)
        self.report(status, msg)

    def do_find(self):
        plate = self.sys.clean_plate(self.plate_var.get())
        if not plate:
            return self.report("error", "Enter a valid plate to search for.")
        node, path = self.sys.registry.search(plate)
        slot = self.sys.slots.find_by_plate(plate)
        if node and slot:
            msg = f"{plate} is in slot {slot.slot_id} (tree search took {len(path)} step(s))."
        elif self.sys.queue.contains(plate):
            msg = f"{plate} is waiting in the queue."
        else:
            msg = f"{plate} was not found."
        messagebox.showinfo("Find Vehicle", msg)
        self.status_var.set(msg)

    def do_undo(self):
        self.report(*self.sys.undo())

    def do_sample(self):
        plates = [("KA01AB", "Car"), ("MH12XY", "EV"), ("DL8CAF", "Truck"), ("TN09ZZ", "Motorcycle"),
                  ("GJ05QR", "Car"), ("UP32LM", "Car"), ("RJ14PK", "EV"), ("KL07DD", "Car"),
                  ("WB02MN", "Car"), ("AP16TT", "Motorcycle"), ("HR26CC", "Car"), ("PB10BB", "Car"),
                  ("MP09AA", "Car"), ("BR01ZX", "EV")]
        for p, t in plates:
            if not self.sys.is_known(p):
                self.sys.park(p, t)
        self.report("ok", "Sample vehicles loaded. The lot has 12 slots, so extra cars joined the queue.")

    def do_reset(self):
        if messagebox.askyesno("Reset", "Delete everything and start over?"):
            self.sys = ParkingSystem()
            self.tree_marks = {"path": [], "found": None}
            self.graph_marks = {"order": [], "path": []}
            self.report("ok", "System reset.")

    def draw_lot(self):
        c = self.lot_canvas
        c.delete("all")
        width = max(c.winfo_width(), 400)
        y = 10
        for zone in sorted({n.zone for n in self.sys.slots}):
            c.create_text(8, y + 25, text=f"Zone {zone}", anchor="w", font=("Segoe UI", 11, "bold"))
            x = 90
            for n in (s for s in self.sys.slots if s.zone == zone):
                if x + 100 > width:
                    x, y = 90, y + 60
                fill = "#c8f7c5" if n.vehicle is None else "#f7c5c5"
                c.create_rectangle(x, y, x + 92, y + 50, fill=fill, outline="#555")
                c.create_text(x + 46, y + 14, text=n.slot_id, font=("Segoe UI", 9, "bold"))
                label = "free" if n.vehicle is None else n.vehicle.plate
                c.create_text(x + 46, y + 34, text=label, font=("Segoe UI", 9))
                x += 100
            y += 70
        c.configure(scrollregion=c.bbox("all") or (0, 0, 0, 0))

    # -------------------- tab 2: linked list --------------------
    def _tab_linked_list(self):
        tab = ttk.Frame(self.tabs, padding=8)
        self.tabs.add(tab, text="Linked List (Slots)")
        ttk.Label(tab, text="Every parking slot is a node. 'Next' shows the pointer to the following node.").pack(anchor="w")
        cols = ("pos", "slot", "zone", "status", "vehicle", "next")
        self.ll_tree = ttk.Treeview(tab, columns=cols, show="headings", height=14)
        for c, t, w in zip(cols, ["#", "Slot", "Zone", "Status", "Vehicle", "Next ->"], [50, 80, 70, 100, 140, 100]):
            self.ll_tree.heading(c, text=t)
            self.ll_tree.column(c, width=w, anchor="center")
        self.ll_tree.pack(fill="both", expand=True, pady=6)
        row = ttk.Frame(tab)
        row.pack(fill="x")
        self.zone_var = tk.StringVar(value="A")
        ttk.Label(row, text="Zone:").pack(side="left")
        ttk.Combobox(row, textvariable=self.zone_var, values=["A", "B", "C"], state="readonly", width=4).pack(side="left", padx=4)
        ttk.Button(row, text="Append Slot (add node at tail)", command=self.do_add_slot).pack(side="left", padx=4)
        ttk.Button(row, text="Delete Selected Slot", command=self.do_remove_slot).pack(side="left", padx=4)
        self.ll_search = tk.StringVar()
        ttk.Entry(row, textvariable=self.ll_search, width=12).pack(side="left", padx=(20, 4))
        ttk.Button(row, text="Search Plate (linear scan)", command=self.do_ll_search).pack(side="left")
        self.ll_info = tk.StringVar()
        ttk.Label(tab, textvariable=self.ll_info).pack(anchor="w", pady=4)

    def do_add_slot(self):
        sid = self.sys.add_slot(self.zone_var.get())
        self.report("ok", f"Slot {sid} appended to the linked list.")

    def do_remove_slot(self):
        sel = self.ll_tree.selection()
        if not sel:
            return self.report("error", "Select a slot in the table first.")
        sid = self.ll_tree.item(sel[0])["values"][1]
        if self.sys.remove_slot(str(sid)):
            self.report("ok", f"Slot {sid} deleted from the linked list.")
        else:
            self.report("error", f"Slot {sid} is occupied and cannot be deleted.")

    def do_ll_search(self):
        plate = self.sys.clean_plate(self.ll_search.get())
        if not plate:
            return self.report("error", "Enter a valid plate.")
        steps = 0
        for i, n in enumerate(self.sys.slots, 1):
            steps = i
            if n.vehicle and n.vehicle.plate == plate:
                items = self.ll_tree.get_children()
                self.ll_tree.selection_set(items[i - 1])
                self.ll_tree.see(items[i - 1])
                self.ll_info.set(f"Found {plate} at node #{i} ({n.slot_id}) after {steps} comparison(s).")
                return
        self.ll_info.set(f"{plate} not found after scanning all {steps} node(s).")

    # -------------------- tab 3: queue --------------------
    def _tab_queue(self):
        tab = ttk.Frame(self.tabs, padding=8)
        self.tabs.add(tab, text="Queue (Waiting)")
        ttk.Label(tab, text="First In, First Out: cars wait here when the lot is full. "
                            "A freed slot is given to the front car automatically.").pack(anchor="w")
        self.q_list = tk.Listbox(tab, font=("Consolas", 11), height=14)
        self.q_list.pack(fill="both", expand=True, pady=6)
        self._button_row(tab, [
            ("Join Queue (plate on Dashboard)", self.do_join_queue),
            ("Serve Front (Dequeue & Park)", self.do_serve),
            ("Front Leaves Queue (Dequeue)", self.do_leave_queue),
            ("Peek Front", self.do_peek_queue)])
        self.q_info = tk.StringVar()
        ttk.Label(tab, textvariable=self.q_info).pack(anchor="w")

    def do_join_queue(self):
        status, msg = self.sys.join_queue(self.plate_var.get(), self.type_var.get())
        if status != "error":
            self.plate_var.set("")
        self.report(status, msg)

    def do_serve(self):
        self.report(*self.sys.serve_front())

    def do_leave_queue(self):
        self.report(*self.sys.leave_queue())

    def do_peek_queue(self):
        v = self.sys.queue.peek()
        self.q_info.set(f"Front of queue: {v.plate} ({v.vtype})" if v else "The queue is empty.")

    # -------------------- tab 4: stack --------------------
    def _tab_stack(self):
        tab = ttk.Frame(self.tabs, padding=8)
        self.tabs.add(tab, text="Stack (Undo)")
        ttk.Label(tab, text="Last In, First Out: every action is pushed here. Undo pops the top action.").pack(anchor="w")
        self.s_list = tk.Listbox(tab, font=("Consolas", 11), height=14)
        self.s_list.pack(fill="both", expand=True, pady=6)
        self._button_row(tab, [("Undo (Pop)", self.do_undo), ("Peek Top", self.do_peek_stack),
                               ("Clear History", self.do_clear_stack)])
        self.s_info = tk.StringVar()
        ttk.Label(tab, textvariable=self.s_info).pack(anchor="w")

    @staticmethod
    def fmt_action(a):
        if a[0] == "PARK":
            return f"PARK   {a[1]} -> slot {a[2]}" + ("  (from queue)" if a[3] else "")
        if a[0] == "EXIT":
            return f"EXIT   {a[1].plate} left {a[2]}  (${a[3]:.2f})"
        return f"QUEUE  {a[1]} joined the queue"

    def do_peek_stack(self):
        top = self.sys.history.peek()
        self.s_info.set("Top: " + self.fmt_action(top) if top else "The stack is empty.")

    def do_clear_stack(self):
        self.sys.history.clear()
        self.report("ok", "Undo history cleared.")

    # -------------------- tab 5: tree --------------------
    def _tab_tree(self):
        tab = ttk.Frame(self.tabs, padding=8)
        self.tabs.add(tab, text="Binary Search Tree")
        ttk.Label(tab, text="Parked vehicles are stored by plate in a BST for fast lookup (smaller plates go left).").pack(anchor="w")
        row = ttk.Frame(tab)
        row.pack(fill="x", pady=4)
        self.tree_search_var = tk.StringVar()
        ttk.Entry(row, textvariable=self.tree_search_var, width=14).pack(side="left", padx=3)
        for text, cmd in [("Search", self.do_tree_search), ("In-order", lambda: self.show_traversal("In-order")),
                          ("Pre-order", lambda: self.show_traversal("Pre-order")),
                          ("Post-order", lambda: self.show_traversal("Post-order")),
                          ("Clear Highlight", self.do_tree_clear)]:
            ttk.Button(row, text=text, command=cmd).pack(side="left", padx=3)
        box = ttk.Frame(tab)
        box.pack(fill="both", expand=True)
        self.tree_canvas = tk.Canvas(box, bg="white", highlightthickness=1, highlightbackground="#bbb")
        hs = ttk.Scrollbar(box, orient="horizontal", command=self.tree_canvas.xview)
        self.tree_canvas.configure(xscrollcommand=hs.set)
        self.tree_canvas.pack(fill="both", expand=True)
        hs.pack(fill="x")
        self.tree_info = tk.StringVar()
        ttk.Label(tab, textvariable=self.tree_info, wraplength=980).pack(anchor="w", pady=4)

    def do_tree_search(self):
        plate = self.sys.clean_plate(self.tree_search_var.get())
        if not plate:
            return self.report("error", "Enter a valid plate.")
        node, path = self.sys.registry.search(plate)
        self.tree_marks = {"path": path, "found": plate if node else None}
        route = " -> ".join(path) if path else "(tree is empty)"
        self.tree_info.set(("FOUND" if node else "NOT FOUND") + f": {plate}. Path followed: {route}")
        self.draw_tree()

    def show_traversal(self, kind):
        r = self.sys.registry
        data = {"In-order": r.inorder, "Pre-order": r.preorder, "Post-order": r.postorder}[kind]()
        self.tree_info.set(f"{kind}: " + (", ".join(data) if data else "(empty tree)"))

    def do_tree_clear(self):
        self.tree_marks = {"path": [], "found": None}
        self.draw_tree()

    def draw_tree(self):
        c = self.tree_canvas
        c.delete("all")
        root = self.sys.registry.root
        if root is None:
            c.create_text(300, 80, text="The tree is empty - park some vehicles first.", font=("Segoe UI", 12))
            c.configure(scrollregion=(0, 0, 600, 160))
            return
        pos, counter = {}, [0]

        def place(n, depth):
            if n:
                place(n.left, depth + 1)
                pos[n.key] = (50 + counter[0] * 85, 40 + depth * 70)
                counter[0] += 1
                place(n.right, depth + 1)
        place(root, 0)

        def edges(n):
            for child in (n.left, n.right):
                if child:
                    c.create_line(*pos[n.key], *pos[child.key], width=2, fill="#888")
                    edges(child)
        edges(root)
        for key, (x, y) in pos.items():
            if key == self.tree_marks["found"]:
                fill = "#7bed9f"
            elif key in self.tree_marks["path"]:
                fill = "#ffcc66"
            else:
                fill = "#dfe9f5"
            c.create_oval(x - 38, y - 18, x + 38, y + 18, fill=fill, outline="#345")
            c.create_text(x, y, text=key, font=("Consolas", 9, "bold"))
        c.configure(scrollregion=(0, 0, counter[0] * 85 + 60, 100 + self.sys.registry.height() * 70))

    # -------------------- tab 6: graph --------------------
    def _tab_graph(self):
        tab = ttk.Frame(self.tabs, padding=8)
        self.tabs.add(tab, text="Graph (Road Map)")
        ttk.Label(tab, text="Roads connect the Entrance, zones and Exit. Numbers are travel costs. "
                            "Dijkstra chooses the nearest zone with a free slot.").pack(anchor="w")
        row = ttk.Frame(tab)
        row.pack(fill="x", pady=4)
        nodes = list(self.sys.graph.adj)
        self.g_start, self.g_end = tk.StringVar(value="Entrance"), tk.StringVar(value="Exit")
        ttk.Label(row, text="From:").pack(side="left")
        ttk.Combobox(row, textvariable=self.g_start, values=nodes, state="readonly", width=9).pack(side="left", padx=3)
        ttk.Label(row, text="To:").pack(side="left")
        ttk.Combobox(row, textvariable=self.g_end, values=nodes, state="readonly", width=9).pack(side="left", padx=3)
        for text, cmd in [("BFS", self.do_bfs), ("DFS", self.do_dfs), ("Shortest Path (Dijkstra)", self.do_dijkstra),
                          ("Clear", self.do_graph_clear)]:
            ttk.Button(row, text=text, command=cmd).pack(side="left", padx=3)
        row2 = ttk.Frame(tab)
        row2.pack(fill="x", pady=2)
        self.road_var = tk.StringVar()
        self.road_combo = ttk.Combobox(row2, textvariable=self.road_var, state="readonly", width=30)
        self.road_combo.pack(side="left", padx=3)
        ttk.Button(row2, text="Open / Close Road", command=self.do_toggle_road).pack(side="left", padx=3)
        self.g_canvas = tk.Canvas(tab, bg="white", highlightthickness=1, highlightbackground="#bbb", height=380)
        self.g_canvas.pack(fill="both", expand=True, pady=4)
        self.g_info = tk.StringVar()
        ttk.Label(tab, textvariable=self.g_info, wraplength=980).pack(anchor="w")

    def do_bfs(self):
        order = self.sys.graph.bfs(self.g_start.get())
        self.graph_marks = {"order": order, "path": []}
        self.g_info.set("BFS (level by level) from " + self.g_start.get() + ": " + " -> ".join(order))
        self.draw_graph()

    def do_dfs(self):
        order = self.sys.graph.dfs(self.g_start.get())
        self.graph_marks = {"order": order, "path": []}
        self.g_info.set("DFS (deep first) from " + self.g_start.get() + ": " + " -> ".join(order))
        self.draw_graph()

    def do_dijkstra(self):
        s, e = self.g_start.get(), self.g_end.get()
        path, cost = self.sys.graph.shortest_path(s, e)
        if path is None:
            self.graph_marks = {"order": [], "path": []}
            self.g_info.set(f"No route from {s} to {e}: roads are closed.")
        else:
            self.graph_marks = {"order": [], "path": path}
            self.g_info.set(f"Shortest path {s} to {e}: {' -> '.join(path)}  (total cost {cost})")
        self.draw_graph()

    def do_graph_clear(self):
        self.graph_marks = {"order": [], "path": []}
        self.g_info.set("")
        self.draw_graph()

    def do_toggle_road(self):
        i = self.road_combo.current()
        if i < 0:
            return self.report("error", "Choose a road from the list first.")
        a, b, _ = self.sys.graph.edges()[i]
        closed = self.sys.graph.toggle_road(a, b)
        msg = f"Road {a} - {b} is now {'CLOSED' if closed else 'OPEN'}."
        self.sys.log_msg(msg)
        self.graph_marks = {"order": [], "path": []}
        self.report("ok", msg)

    def draw_graph(self):
        g, c = self.sys.graph, self.g_canvas
        c.delete("all")
        path_edges = {frozenset(p) for p in zip(self.graph_marks["path"], self.graph_marks["path"][1:])}
        for a, b, w in g.edges():
            (x1, y1), (x2, y2) = g.pos[a], g.pos[b]
            if g.is_closed(a, b):
                c.create_line(x1, y1, x2, y2, width=3, fill="#d33", dash=(6, 4))
            elif frozenset((a, b)) in path_edges:
                c.create_line(x1, y1, x2, y2, width=6, fill="#ff9f1a")
            else:
                c.create_line(x1, y1, x2, y2, width=2, fill="#777")
            c.create_rectangle((x1 + x2) / 2 - 11, (y1 + y2) / 2 - 10, (x1 + x2) / 2 + 11, (y1 + y2) / 2 + 10,
                               fill="white", outline="")
            c.create_text((x1 + x2) / 2, (y1 + y2) / 2, text=str(w), font=("Segoe UI", 10, "bold"))
        for name, (x, y) in g.pos.items():
            if name in self.graph_marks["path"]:
                fill = "#ffcc66"
            elif name in self.graph_marks["order"]:
                fill = "#a5d8ff"
            else:
                fill = "#e8e8e8"
            c.create_oval(x - 36, y - 30, x + 36, y + 30, fill=fill, outline="#345", width=2)
            if name in "ABC":
                label = f"Zone {name}\n{self.sys.slots.count_free(name)} free"
            else:
                label = name
            c.create_text(x, y, text=label, font=("Segoe UI", 9, "bold"), justify="center")
            if name in self.graph_marks["order"]:
                c.create_text(x, y - 42, text=f"#{self.graph_marks['order'].index(name) + 1}",
                              font=("Segoe UI", 10, "bold"), fill="#1864ab")
        c.create_text(10, 365, anchor="w", fill="#d33", text="Red dashed = closed road   Orange = shortest path   Blue = visit order")

    def refresh_road_combo(self):
        idx = self.road_combo.current()
        vals = [f"{a} - {b}  (cost {w})" + ("  [CLOSED]" if self.sys.graph.is_closed(a, b) else "")
                for a, b, w in self.sys.graph.edges()]
        self.road_combo["values"] = vals
        if idx >= 0:
            self.road_combo.current(idx)

    # -------------------- tab 7: log --------------------
    def _tab_log(self):
        tab = ttk.Frame(self.tabs, padding=8)
        self.tabs.add(tab, text="Activity Log")
        frame, self.log_text = self._readonly_text(tab)
        frame.pack(fill="both", expand=True)
        self._button_row(tab, [("Save Log to File", self.do_save_log), ("Clear Log", self.do_clear_log)])

    def do_save_log(self):
        path = filedialog.asksaveasfilename(defaultextension=".txt", filetypes=[("Text", "*.txt")])
        if path:
            with open(path, "w", encoding="utf-8") as f:
                f.write("\n".join(self.sys.log))
            self.status_var.set(f"Log saved to {path}")

    def do_clear_log(self):
        self.sys.log.clear()
        self.refresh_all()

    # -------------------- tab 8: guide --------------------
    def _tab_guide(self):
        tab = ttk.Frame(self.tabs, padding=8)
        self.tabs.add(tab, text="DS Guide")
        frame, txt = self._readonly_text(tab, height=20)
        frame.pack(fill="both", expand=True)
        self._set_text(txt, (
            "WHERE EACH DATA STRUCTURE IS USED\n\n"
            "LINKED LIST  - the parking lot. Add slot = append at tail O(1); delete slot = relink pointers O(n); "
            "search a plate = walk the nodes O(n).\n\n"
            "QUEUE (FIFO) - cars that arrive when the lot is full. enqueue O(1), dequeue O(1). "
            "When a car exits, the front car parks automatically.\n\n"
            "STACK (LIFO) - history of actions. push on every park/exit/queue, pop on Undo. O(1).\n\n"
            "BINARY SEARCH TREE - registry of parked plates. insert/search/delete are O(h), "
            "about O(log n) when the tree is balanced. In-order traversal gives plates sorted A-Z.\n\n"
            "GRAPH - road map. BFS and DFS explore the map; Dijkstra's algorithm "
            "(with a min-heap) finds the cheapest route, and it decides which zone a new car is sent to. "
            "Closing a road changes the answer.\n\n"
            "TRY THIS: Load Sample Data -> exit a car and watch the queue advance -> press Undo twice -> "
            "close roads on the Graph tab and park again.\n"))

    # -------------------- refresh --------------------
    def refresh_all(self):
        s = self.sys
        total, free = s.slots.count(), s.slots.count_free()
        self.stats_var.set(f"Total: {total}   Occupied: {total - free}   Free: {free}   "
                           f"Waiting: {len(s.queue)}   Revenue: ${s.revenue:.2f}")
        self.draw_lot()
        self.ll_tree.delete(*self.ll_tree.get_children())
        for i, n in enumerate(s.slots, 1):
            self.ll_tree.insert("", "end", values=(
                i, n.slot_id, n.zone, "Free" if n.vehicle is None else "Occupied",
                n.vehicle.plate if n.vehicle else "-", n.next.slot_id if n.next else "None"))
        self.ll_info.set(f"List size: {s.slots.size} nodes   Head: {s.slots.head.slot_id if s.slots.head else 'None'}   "
                         f"Tail: {s.slots.tail.slot_id if s.slots.tail else 'None'}")
        self.q_list.delete(0, "end")
        for i, v in enumerate(s.queue, 1):
            self.q_list.insert("end", f"{i}. {v.plate}  ({v.vtype})" + ("   <- FRONT" if i == 1 else ""))
        self.q_info.set(f"{len(s.queue)} vehicle(s) waiting.")
        self.s_list.delete(0, "end")
        for a in s.history.top_first():
            self.s_list.insert("end", self.fmt_action(a))
        if self.s_list.size():
            self.s_list.itemconfig(0, bg="#fff3bf")
        self.s_info.set(f"{len(s.history)} action(s) on the stack (top is highlighted).")
        self.draw_tree()
        self.refresh_road_combo()
        self.draw_graph()
        self._set_text(self.log_text, "\n".join(s.log) if s.log else "No activity yet.")
        self.log_text.see("end")


if __name__ == "__main__":
    App().mainloop()
