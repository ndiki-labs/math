module
import all TeamC32LongDetours
import all Erdos556External.EvenAdaptiveDetourNumbers

namespace Erdos556External.TeamC30CyclicNumbers

open EvenAdaptiveDetourNumbers (pathStart)
set_option autoImplicit false

abbrev LongMargin := TeamC32LongDetours.LongMargin

def blockChoice (d p threshold : Nat) : Nat :=
  let old := max 7 (threshold-1)
  if p+5 ≤ 4*((d-1)-(old-1)) then old else max 7 (threshold-2)

structure PathPlan (s d links p : Nat) where
  threshold : Nat
  width : Nat
  block : Nat
  large : 7 ≤ threshold
  connected : threshold ≤ links
  fits : threshold ≤ p+2
  wide : 8 ≤ width
  tight : 4*d ≤ s+5 → width=8
  blockLarge : 7 ≤ block
  blockRoom : threshold-1 ≤ block+1
  margin : p+5 ≤ 4*((d-1)-(block-1))
  stockFit : 7+(p+2)/2 ≤ d-1
  ear : threshold-1 ≤ block ∨ s-1 < p+1+block+block*7
  departs : EvenCyclicDepartureCapacity.Enough p width (threshold-1)
  detours : ∀ q, 7 ≤ q → q+2 ≤ width → ∃ a, 4 ≤ a ∧ a ≤ 6 ∧ LongMargin s d p q a

def pathRow (s d links p threshold width : Nat) : Bool :=
  let block := blockChoice d p threshold
  decide (7 ≤ threshold ∧ threshold ≤ links ∧ threshold ≤ p+2 ∧ 8 ≤ width ∧
    (4*d ≤ s+5 → width=8) ∧ 7 ≤ block ∧ threshold-1 ≤ block+1 ∧
    p+5 ≤ 4*((d-1)-(block-1)) ∧ 7+(p+2)/2 ≤ d-1 ∧
    (threshold-1 ≤ block ∨ s-1 < p+1+block+block*7) ∧
    EvenCyclicDepartureCapacity.Enough p width (threshold-1)) &&
    (List.range (width-8)).all (fun j => TeamC32LongDetours.detour s d p (7+j))

def path_row_sound {s d links p threshold width : Nat}
    (checked : pathRow s d links p threshold width=true) :
    PathPlan s d links p := by
  unfold pathRow at checked
  obtain ⟨row, detours⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨large, connected, fits, wide, tight, blockLarge, blockRoom, margin, stockFit, ear, departs⟩ :=
    of_decide_eq_true row
  refine ⟨threshold,width,blockChoice d p threshold,large,connected,fits,wide,tight,blockLarge,
    blockRoom,margin,stockFit,ear,departs,?_⟩
  intro q long budget
  have test := List.all_eq_true.mp detours (q-7) (List.mem_range.mpr (by omega))
  rw [show 7+(q-7)=q by omega] at test
  exact TeamC32LongDetours.detour_sound test

def shortFan (s d p : Nat) : Nat :=
  if s-1-(p+1) < 4*(d-1-(p+2)/2) ∧ p+6 < d-1 then 3 else 4

def ShortPlan (s d links p : Nat) : Prop :=
  let δ := d-1
  let m := 4*d-s-3
  let fan := shortFan s d p
  (p ≤ 12 ∧ 22 ≤ δ ∧ p+1 < links-1) ∨
    (13 ≤ p ∧ p+fan+3 < δ ∧ s-1-(p+1) < (fan+1)*(δ-(p+2)/2) ∧
      ((p+1 < links-1 ∧ (p+2)/2+(p+3-m) ≤ δ) ∨ 2*p+4 < links-1+m ∨ p+2 ≤ m))

instance (s d links p : Nat) : Decidable (ShortPlan s d links p) := by
  unfold ShortPlan
  infer_instance

structure OrderPlan (s d links : Nat) where
  order : 60 ≤ s
  degree : 22 ≤ d
  density : s+5 ≤ 4*d
  linkFloor : 8 ≤ links
  linkCeiling : links ≤ 26
  stock : 26 ≤ (d-1)+(4*d-s-3)
  payment : 19 ≤ (links-1)+(4*d-s-3)
  thin : 4*d < s+20 → 23 ≤ d-1
  short : ∀ p, pathStart s d ≤ p → 3 ≤ p → p ≤ 15 → ShortPlan s d links p
  paths : ∀ p, max 10 (pathStart s d) ≤ p → p ≤ 27 → PathPlan s d links p

def orderRow (s d links : Nat) (threshold width : Nat → Nat) : Bool :=
  let start := max 10 (pathStart s d)
  decide (60 ≤ s ∧ 22 ≤ d ∧ s+5 ≤ 4*d ∧ 8 ≤ links ∧ links ≤ 26 ∧
    26 ≤ (d-1)+(4*d-s-3) ∧ 19 ≤ (links-1)+(4*d-s-3) ∧ (4*d < s+20 → 23 ≤ d-1)) &&
    (List.range 16).all (fun p=>decide (pathStart s d ≤ p ∧ 3 ≤ p → ShortPlan s d links p)) &&
    (List.range (28-start)).all (fun i =>
      let p := start+i
      pathRow s d links p (threshold p) (width p))

def order_row_sound {s d links : Nat} {threshold width : Nat → Nat}
    (checked : orderRow s d links threshold width=true) : OrderPlan s d links := by
  let start := max 10 (pathStart s d)
  unfold orderRow at checked
  obtain ⟨settings,paths⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨row,short⟩ := Bool.and_eq_true_iff.mp settings
  obtain ⟨order,degree,density,linksBound,limit,stock,payment,thin⟩ := of_decide_eq_true row
  refine ⟨order,degree,density,linksBound,limit,stock,payment,thin,?_,?_⟩
  · intro p lower long roof
    have test := List.all_eq_true.mp short p (List.mem_range.mpr (by omega))
    exact (of_decide_eq_true test) ⟨lower,long⟩
  intro p lower upper
  have test := List.all_eq_true.mp paths (p-start) (List.mem_range.mpr (by omega))
  change pathRow s d links (start+(p-start)) (threshold (start+(p-start))) (width (start+(p-start)))=true at test
  rw [show start+(p-start)=p by omega] at test
  exact path_row_sound test

def offsetCell (s d : Nat) (cells : Array (Nat × Nat)) (p : Nat) : Nat × Nat :=
  cells[p-max 10 (pathStart s d)]?.getD (0,0)

def checkedCells (s d links : Nat) (cells : Array (Nat × Nat)) : Bool :=
  orderRow s d links (fun p=>(offsetCell s d cells p).1) (fun p=>(offsetCell s d cells p).2)

def cells_sound {s d links : Nat} {cells : Array (Nat × Nat)}
    (checked : checkedCells s d links cells=true) : OrderPlan s d links :=
  order_row_sound checked

#print axioms cells_sound
end Erdos556External.TeamC30CyclicNumbers
