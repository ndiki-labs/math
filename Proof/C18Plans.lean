module
import all TeamC18Foundation
import all TeamC32LongDetours
import all C28AugmentedDeparture
import all C30AugmentedBlockRoutes
import all Erdos556External.EvenAdaptiveDetourNumbers

namespace Erdos556External.C18DeparturePlan
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open C18ProfileTables EvenAdaptiveDetourNumbers
set_option autoImplicit false
universe u

def additional (_s _d _p _q : Nat) : Prop := False

instance (s d p q : Nat) : Decidable (additional s d p q) := by
  unfold additional
  infer_instance

structure Plan (s d links p : Nat) where
  arrivals : Nat
  width : Nat
  block : Nat
  positive : 0<arrivals
  connected : arrivals+1≤links
  room : arrivals≤p+1
  wide : 8≤width
  tight : width=8
  large : 7≤block
  margin : p+5≤4*((d-1)-(block-1))
  stockPaid : (p+2)/2≤d-1
  ear : arrivals≤block ∨
    (arrivals≤block+1 ∧ s-1<p+1+block+block*((d-1)-(p+2)/2)) ∨
    (16≤p ∧ arrivals≤block+2 ∧ 1≤(d-1)-(p+2)/2 ∧
      s-1<p+1+block+1+(block-3)*((d-1)-(p+2)/2))
  enough : EvenCyclicDepartureCapacity.Enough p width arrivals
  detours : ∀ q,7≤q → q+2≤width →
    (∃ a,4≤a ∧ a≤6 ∧ TeamC32LongDetours.LongMargin s d p q a) ∨ additional s d p q

def check (s d k p a w b : Nat) : Bool :=
  decide (0<a ∧ a+1≤k ∧ a≤p+1 ∧ 8≤w ∧ (w=8) ∧ 7≤b ∧
      p+5≤4*((d-1)-(b-1)) ∧ (p+2)/2≤d-1 ∧
      (a≤b ∨ (a≤b+1 ∧ s-1<p+1+b+b*((d-1)-(p+2)/2)) ∨
      (16≤p ∧ a≤b+2 ∧ 1≤(d-1)-(p+2)/2 ∧ s-1<p+1+b+1+(b-3)*((d-1)-(p+2)/2))) ∧
      EvenCyclicDepartureCapacity.Enough p w a) &&
    (List.range (w-8)).all (fun j=>TeamC32LongDetours.detour s d p (7+j) || decide (additional s d p (7+j)))

def sound {s d k p a w b : Nat} (checked : check s d k p a w b=true) : Plan s d k p := by
  have ⟨clauses,history⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨positive,connected,room,wide,tight,large,margin,stockPaid,ear,enough⟩ := of_decide_eq_true clauses
  refine ⟨a,w,b,positive,connected,room,wide,tight,large,margin,stockPaid,ear,enough,?_⟩
  intro q low roof
  have exactRow := List.all_eq_true.mp history (q-7) (List.mem_range.mpr (by omega))
  rw [show 7+(q-7)=q by omega] at exactRow
  rcases Bool.or_eq_true_iff.mp exactRow with old|now
  · exact Or.inl (TeamC32LongDetours.detour_sound old)
  exact Or.inr (of_decide_eq_true now)

theorem route {V : Type u} [Fintype V] {s d k p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (plan : Plan s d k p) (size : Fintype.card V=s-1)
    (minimum : ∀ v,d-1≤degree G.Adj v) (absent : ¬Extends P)
    (network : ∀ D : Set V,D.ncard<k-1 → (G.induce Dᶜ).Connected)
    (_long : 12≤p) (roof : p≤15) :
    (∃ i j : Fin (p+1),i.val+8 ≤ j.val ∧ j.val ≤ i.val+plan.width ∧
      ∃ q : Nat,3≤q ∧ ∃ Q : Path G.Adj (q+1),(∀ a b,P.vertex a≠Q.vertex b) ∧
      G.Adj (P.vertex i) (Q.vertex 0) ∧ G.Adj (Q.vertex (Fin.last q)) (P.vertex j)) ∨
    (∀ v : Outside P,Nat.card {w : Outside P // (GraphPathComponents.outsideGraph G P).Reachable v w}≤2) := by
  have conn (D : Set V) (few : D.ncard<plan.arrivals) : (G.induce Dᶜ).Connected :=
    network D (few.trans_le (by have h:=plan.connected;omega))
  have stock : (d-1)-(p+2)/2+(p+2)/2≤d-1 := by have h:=plan.stockPaid;omega
  rcases plan.ear with old|⟨arrive,budget⟩|⟨enough,arrive,positive,budget⟩
  · rcases C30ExteriorRecruit.recruit G minimum (show 3≤plan.block by have h:=plan.large;omega)
      P plan.margin absent with ⟨B,_⟩|tiny
    · exact Or.inl (C50ExteriorCyclicRoutes.route_from_block G conn P B plan.large plan.positive old plan.room plan.wide plan.enough)
    exact Or.inr tiny
  · exact C30AugmentedBlockRoutes.route_or_small_components G P minimum absent plan.margin
      plan.large arrive plan.positive plan.room plan.wide plan.enough stock (size.symm ▸ budget) conn
  exact C28AugmentedDeparture.route_or_small_components G P minimum absent plan.margin
    plan.large arrive plan.positive plan.room plan.wide plan.enough stock positive (size.symm ▸ budget) enough (by omega) conn

#print axioms route
end Erdos556External.C18DeparturePlan

namespace Erdos556External.C18PathBook
open C18ProfileTables C18DeparturePlan EvenAdaptiveDetourNumbers
set_option autoImplicit false

def Ready (s : Nat) : Prop :=
  ∀ p,12≤p → p≤15 → pathStart s (degree s)≤p → Nonempty (Plan s (degree s) (links s) p)

def cell (table : Array (Nat×Nat×Nat)) (p : Nat) : Nat×Nat×Nat := table[p-12]?.getD (0,0,0)

def Valid (s : Nat) (table : Array (Nat×Nat×Nat)) : Prop :=
  ∀ p : Fin 16,12≤p.val → pathStart s (degree s)≤p.val →
    let row := cell table p.val
    check s (degree s) (links s) p.val row.1 row.2.1 row.2.2=true

instance (s : Nat) (table : Array (Nat×Nat×Nat)) : Decidable (Valid s table) := by
  unfold Valid
  infer_instance

theorem ready_of_check {s : Nat} {table : Array (Nat×Nat×Nat)} (valid : Valid s table) : Ready s := by
  intro p long roof start
  exact ⟨sound (valid ⟨p,by omega⟩ long start)⟩

end Erdos556External.C18PathBook

namespace Erdos556External.C18PathBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells36 : Array (Nat×Nat×Nat) := #[(9,8,8), (9,8,8), (9,8,8), (9,8,8)]
private theorem ready36 : Ready 36 := ready_of_check (table:=cells36) (by decide +kernel)

private def cells37 : Array (Nat×Nat×Nat) := #[(9,8,8), (9,8,8), (9,8,8), (9,8,8)]
private theorem ready37 : Ready 37 := ready_of_check (table:=cells37) (by decide +kernel)

private def cells38 : Array (Nat×Nat×Nat) := #[(9,8,8), (9,8,8), (9,8,8), (9,8,8)]
private theorem ready38 : Ready 38 := ready_of_check (table:=cells38) (by decide +kernel)

private def cells39 : Array (Nat×Nat×Nat) := #[(9,8,8), (9,8,8), (9,8,8), (9,8,8)]
private theorem ready39 : Ready 39 := ready_of_check (table:=cells39) (by decide +kernel)

private def cells40 : Array (Nat×Nat×Nat) := #[(9,8,8), (9,8,8), (9,8,8), (9,8,8)]
private theorem ready40 : Ready 40 := ready_of_check (table:=cells40) (by decide +kernel)

private def cells41 : Array (Nat×Nat×Nat) := #[(9,8,8), (9,8,8), (9,8,8), (9,8,8)]
private theorem ready41 : Ready 41 := ready_of_check (table:=cells41) (by decide +kernel)

private def cells42 : Array (Nat×Nat×Nat) := #[(9,8,8), (9,8,8), (9,8,8), (9,8,8)]
private theorem ready42 : Ready 42 := ready_of_check (table:=cells42) (by decide +kernel)

private def cells43 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (9,8,9), (9,8,9)]
private theorem ready43 : Ready 43 := ready_of_check (table:=cells43) (by decide +kernel)

theorem block36 (s : Nat) (lo : 36≤s) (hi : s<44) : Ready s := by
  have which : s=36 ∨ s=37 ∨ s=38 ∨ s=39 ∨ s=40 ∨ s=41 ∨ s=42 ∨ s=43 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ready36
  · exact ready37
  · exact ready38
  · exact ready39
  · exact ready40
  · exact ready41
  · exact ready42
  · exact ready43
end Erdos556External.C18PathBook

namespace Erdos556External.C18PathBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells44 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (9,8,9), (9,8,9)]
private theorem ready44 : Ready 44 := ready_of_check (table:=cells44) (by decide +kernel)

private def cells45 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (9,8,9), (9,8,9)]
private theorem ready45 : Ready 45 := ready_of_check (table:=cells45) (by decide +kernel)

private def cells46 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (9,8,9), (9,8,9)]
private theorem ready46 : Ready 46 := ready_of_check (table:=cells46) (by decide +kernel)

private def cells47 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (9,8,9), (9,8,9)]
private theorem ready47 : Ready 47 := ready_of_check (table:=cells47) (by decide +kernel)

private def cells48 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (9,8,9), (9,8,9)]
private theorem ready48 : Ready 48 := ready_of_check (table:=cells48) (by decide +kernel)

private def cells49 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (9,8,9), (9,8,9)]
private theorem ready49 : Ready 49 := ready_of_check (table:=cells49) (by decide +kernel)

private def cells50 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (9,8,9), (9,8,9)]
private theorem ready50 : Ready 50 := ready_of_check (table:=cells50) (by decide +kernel)

private def cells51 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (9,8,9), (9,8,9)]
private theorem ready51 : Ready 51 := ready_of_check (table:=cells51) (by decide +kernel)

theorem block44 (s : Nat) (lo : 44≤s) (hi : s<52) : Ready s := by
  have which : s=44 ∨ s=45 ∨ s=46 ∨ s=47 ∨ s=48 ∨ s=49 ∨ s=50 ∨ s=51 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ready44
  · exact ready45
  · exact ready46
  · exact ready47
  · exact ready48
  · exact ready49
  · exact ready50
  · exact ready51
end Erdos556External.C18PathBook

namespace Erdos556External.C18PathBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells52 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (9,8,9), (9,8,9)]
private theorem ready52 : Ready 52 := ready_of_check (table:=cells52) (by decide +kernel)

private def cells53 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (9,8,9), (9,8,9)]
private theorem ready53 : Ready 53 := ready_of_check (table:=cells53) (by decide +kernel)

private def cells54 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (9,8,9), (9,8,9)]
private theorem ready54 : Ready 54 := ready_of_check (table:=cells54) (by decide +kernel)

private def cells55 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (9,8,9), (9,8,9)]
private theorem ready55 : Ready 55 := ready_of_check (table:=cells55) (by decide +kernel)

private def cells56 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (9,8,9), (9,8,9)]
private theorem ready56 : Ready 56 := ready_of_check (table:=cells56) (by decide +kernel)

private def cells57 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (9,8,9), (9,8,9)]
private theorem ready57 : Ready 57 := ready_of_check (table:=cells57) (by decide +kernel)

private def cells58 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (9,8,9), (9,8,9)]
private theorem ready58 : Ready 58 := ready_of_check (table:=cells58) (by decide +kernel)

private def cells59 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (9,8,9), (9,8,9)]
private theorem ready59 : Ready 59 := ready_of_check (table:=cells59) (by decide +kernel)

theorem block52 (s : Nat) (lo : 52≤s) (hi : s<60) : Ready s := by
  have which : s=52 ∨ s=53 ∨ s=54 ∨ s=55 ∨ s=56 ∨ s=57 ∨ s=58 ∨ s=59 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ready52
  · exact ready53
  · exact ready54
  · exact ready55
  · exact ready56
  · exact ready57
  · exact ready58
  · exact ready59
end Erdos556External.C18PathBook

namespace Erdos556External.C18PathBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells60 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (9,8,9), (9,8,9)]
private theorem ready60 : Ready 60 := ready_of_check (table:=cells60) (by decide +kernel)

private def cells61 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (9,8,9), (9,8,9)]
private theorem ready61 : Ready 61 := ready_of_check (table:=cells61) (by decide +kernel)

private def cells62 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (9,8,9), (9,8,9)]
private theorem ready62 : Ready 62 := ready_of_check (table:=cells62) (by decide +kernel)

private def cells63 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (9,8,9), (9,8,9)]
private theorem ready63 : Ready 63 := ready_of_check (table:=cells63) (by decide +kernel)

private def cells64 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (9,8,9), (9,8,9)]
private theorem ready64 : Ready 64 := ready_of_check (table:=cells64) (by decide +kernel)

private def cells65 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (9,8,9), (9,8,9)]
private theorem ready65 : Ready 65 := ready_of_check (table:=cells65) (by decide +kernel)

private def cells66 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (9,8,9), (9,8,9)]
private theorem ready66 : Ready 66 := ready_of_check (table:=cells66) (by decide +kernel)

private def cells67 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (9,8,9), (9,8,9)]
private theorem ready67 : Ready 67 := ready_of_check (table:=cells67) (by decide +kernel)

theorem block60 (s : Nat) (lo : 60≤s) (hi : s<68) : Ready s := by
  have which : s=60 ∨ s=61 ∨ s=62 ∨ s=63 ∨ s=64 ∨ s=65 ∨ s=66 ∨ s=67 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ready60
  · exact ready61
  · exact ready62
  · exact ready63
  · exact ready64
  · exact ready65
  · exact ready66
  · exact ready67
end Erdos556External.C18PathBook

namespace Erdos556External.C18PathBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells68 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (9,8,9), (9,8,9)]
private theorem ready68 : Ready 68 := ready_of_check (table:=cells68) (by decide +kernel)

private def cells69 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (9,8,9), (9,8,9)]
private theorem ready69 : Ready 69 := ready_of_check (table:=cells69) (by decide +kernel)

theorem block68 (s : Nat) (lo : 68≤s) (hi : s<70) : Ready s := by
  have which : s=68 ∨ s=69 := by omega
  rcases which with rfl|rfl
  · exact ready68
  · exact ready69
end Erdos556External.C18PathBook

namespace Erdos556External.C18PathBook
set_option autoImplicit false
theorem paths (s : Fin 70) (lower : 36≤s.val) : Ready s.val := by
  have limit := s.isLt
  by_cases left36 : s.val<44
  · exact block36 s.val (by omega) left36
  by_cases left44 : s.val<52
  · exact block44 s.val (by omega) left44
  by_cases left52 : s.val<60
  · exact block52 s.val (by omega) left52
  by_cases left60 : s.val<68
  · exact block60 s.val (by omega) left60
  exact block68 s.val (by omega) limit
end Erdos556External.C18PathBook
