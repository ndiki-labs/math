module
import all C20ProfileTables
import all TeamC32LongDetours
import all C28AugmentedDeparture
import all C30AugmentedBlockRoutes
import all Erdos556External.EvenAdaptiveDetourNumbers

namespace Erdos556External.C20DeparturePlan
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open C20ProfileTables EvenAdaptiveDetourNumbers
set_option autoImplicit false
universe u

def additional (s d p q : Nat) : Prop := 15≤d ∧ ((p=16 ∧ q=7 ∧ s+16≤4*d) ∨ (p=17 ∧ ((q=7 ∧ s+9≤4*d) ∨ (q=8 ∧ s+16≤4*d))))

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
  tight : 4*d≤s+5 → width=8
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
  decide (0<a ∧ a+1≤k ∧ a≤p+1 ∧ 8≤w ∧ (4*d≤s+5 → w=8) ∧ 7≤b ∧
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
    (_long : 14≤p) (roof : p≤17) :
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
end Erdos556External.C20DeparturePlan
