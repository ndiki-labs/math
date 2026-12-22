module
import all Odd37DoubleFourOrders

namespace Erdos556External.Odd37DoubleFourRoutes

open SimpleGraph Erdos556.OddWindows TwoPathExtension PathExtension
open ThreeSegmentFan (Exterior)
open Odd39FanPathLift Odd37DoubleFourOrders
set_option autoImplicit false
universe u

def extra {α : Type u} (b c w : α) (i : Fin 3) : α :=
  if i=0 then b else if i=1 then c else w

private theorem extra_inj {α : Type u} (b c w : α)
    (bc : b ≠ c) (bw : b ≠ w) (cw : c ≠ w) : Function.Injective (extra b c w) := by
  intro i j e
  have cases (k : Fin 3) : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases cases i with rfl|rfl|rfl <;> rcases cases j with rfl|rfl|rfl <;>
    simp_all [extra,bc,bw,cw,Ne.symm bc,Ne.symm bw,Ne.symm cw]

theorem extend {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (m : Fin 3) (b c w : Exterior P Q apart) (bc : b ≠ c) (bw : b ≠ w) (cw : c ≠ w)
    (evenB : ∀ i : Fin 7,i.val%2=0 → G.Adj (Q.vertex i) b.val.val)
    (evenC : ∀ i : Fin 7,i.val%2=0 → G.Adj (Q.vertex i) c.val.val)
    (full : m=2 → ∀ i j : Fin 7,i.val%2=1 → j.val%2=0 → G.Adj (Q.vertex i) (Q.vertex j))
    (a d : Fin 4) (ordered : a.val < d.val)
    (first : G.Adj (label (extra b c w) (row m a)) w.val.val)
    (last : G.Adj (label (extra b c w) (row m d)) w.val.val) :
    OutsideExtension P Q := by
  let X := extra b c w
  obtain ⟨f,inj,start,finish,each⟩ := choose m a d ordered
  have edge (x y : Fin 10) (route : forward m a d x y) : G.Adj (label X x) (label X y) := by
    rcases route with ⟨next,roof⟩|⟨mode,l,r,leftOdd,rightEven⟩|⟨l,even,rfl|rfl⟩|⟨rfl,rfl|rfl⟩
    · exact consecutive X (by omega) next.symm
    · rw [core_label X x l,core_label X y r]
      exact full mode ⟨x.val,l⟩ ⟨y.val,r⟩ leftOdd rightEven
    · rw [core_label X x l]
      exact evenB ⟨x.val,l⟩ even
    · rw [core_label X x l]
      exact evenC ⟨x.val,l⟩ even
    · exact first
    exact last
  apply lift X (extra_inj b c w bc bw cw) (d := 2) f inj (by decide) (by decide) start finish
  intro k
  exact (each k).elim (edge _ _) (fun reverse=>(edge _ _ reverse).symm)

#print axioms extend
end Erdos556External.Odd37DoubleFourRoutes
