module
import all TeamC32LongDetours
import all C38ExteriorBlock5

namespace Erdos556External.TeamC32CyclicNumbers

open EvenAdaptiveDetourNumbers (pathStart)
set_option autoImplicit false

abbrev LongMargin := TeamC32LongDetours.LongMargin

structure PathPlan (s d links p : Nat) where
  threshold : Nat
  width : Nat
  large : 7≤threshold
  connected : threshold≤links
  fits : threshold≤p+2
  wide : 8≤width
  tight : 4*d≤s+5 → width=8
  margin : p+5≤4*((d-1)-(max 7 (threshold-1)-1))
  departs : EvenCyclicDepartureCapacity.Enough p width (threshold-1)
  detours : ∀ q, 7≤q → q+2≤width → ∃ a, 4≤a ∧ a≤6 ∧ LongMargin s d p q a

def pathRow (s d links p threshold width : Nat) : Bool :=
  decide (7≤threshold ∧ threshold≤links ∧ threshold≤p+2 ∧ 8≤width ∧ (4*d≤s+5 → width=8) ∧
    p+5≤4*((d-1)-(max 7 (threshold-1)-1)) ∧ EvenCyclicDepartureCapacity.Enough p width (threshold-1)) &&
    (List.range (width-8)).all (fun j => TeamC32LongDetours.detour s d p (7+j))

def path_row_sound {s d links p threshold width : Nat}
    (checked : pathRow s d links p threshold width=true) :
    PathPlan s d links p := by
  unfold pathRow at checked
  obtain ⟨row, detours⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨large, connected, fits, wide, tight, margin, departs⟩ := of_decide_eq_true row
  refine ⟨threshold,width,large,connected,fits,wide,tight,margin,departs,?_⟩
  intro q long budget
  have test := List.all_eq_true.mp detours (q-7) (List.mem_range.mpr (by omega))
  rw [show 7+(q-7)=q by omega] at test
  exact TeamC32LongDetours.detour_sound test

/-! These are the numerical requirements of the exterior step. The
short detour and connectivity lemmas enter separately in the consumer. -/
structure OrderPlan (s d links : Nat) where
  degree : 23≤d
  density : s+4≤4*d
  linkFloor : 8≤links
  linkCeiling : links≤26
  stock : 26≤(d-1)+(4*d-s-3)
  payment : 19≤(links-1)+(4*d-s-3)
  thin : 4*d<s+20 → 25≤d-1
  paths : ∀ p, max 10 (pathStart s d)≤p → p≤29 → PathPlan s d links p

def orderRow (s d links : Nat) (threshold width : Nat → Nat) : Bool :=
  let start := max 10 (pathStart s d)
  decide (23≤d ∧ s+4≤4*d ∧ 8≤links ∧ links≤26 ∧
    26≤(d-1)+(4*d-s-3) ∧ 19≤(links-1)+(4*d-s-3) ∧ (4*d<s+20 → 25≤d-1)) &&
    (List.range (30-start)).all (fun i =>
      let p := start+i
      pathRow s d links p (threshold p) (width p))

def order_row_sound {s d links : Nat} {threshold width : Nat → Nat}
    (checked : orderRow s d links threshold width=true) : OrderPlan s d links := by
  let start := max 10 (pathStart s d)
  unfold orderRow at checked
  obtain ⟨row,paths⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨degree,density,linksBound,limit,stock,payment,thin⟩ := of_decide_eq_true row
  refine ⟨degree,density,linksBound,limit,stock,payment,thin,?_⟩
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

end Erdos556External.TeamC32CyclicNumbers
