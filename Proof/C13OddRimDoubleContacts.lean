module
import all C13ShortMarkedPaths

/-! Christian Hissibini, private. On a removed shortest odd rim of
length 5, 7, 9 or 11, two double attachments close a 13-cycle when
the terminal shore has the four prescribed even returns. -/
namespace Erdos556External.C13OddRimDoubleContacts

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation)
open RamseyC9 (cycleStep)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def anchor {k : Nat} (a : Fin k) (forward other : Bool) : Fin k :=
  if other then cycleStep a (if forward then 2 else k-2) else a

private theorem arc : ∀ k : Fin 12,5≤k.val → k.val%2=1 →
    ∀ a b : Fin k.val,∀ ha hb : Bool,∃ x y : Bool,∃ g : Fin k.val,
      3≤g.val ∧ g.val%2=1 ∧
      (cycleStep (anchor a ha x) g.val=anchor b hb y ∨
        cycleStep (anchor b hb y) g.val=anchor a ha x) := by decide +kernel

private theorem pair {n k : Nat} {G : Graph n} {r : Rim G k} (E : Exterior G r)
    (odd : k%2=1) (large : 5≤k) (shorter : MissingShorterOdd G k) (u : Fin (n-k))
    (two : E.contact u=2) :
    ∃ a : Fin k,∃ forward : Bool,∀ other : Bool,anchor a forward other∈touches r (E.label u) := by
  change (touches r (E.label u)).card=2 at two
  obtain ⟨a,ha,b,hb,apart⟩ := Finset.one_lt_card.mp (by omega : 1<(touches r (E.label u)).card)
  obtain ⟨g,turn⟩ := (C12SpokeNormalization.idx_bijection a).2 b
  change cycleStep a g.val=b at turn
  have twoGap := spoke_gap G r odd large shorter (E.label u) (E.fresh u) a g.isLt ha (turn.symm ▸ hb)
  rcases twoGap with zero | forward | backward
  · rw [zero] at turn
    have id : cycleStep a 0=a := by apply Fin.ext;change (a.val+0)%k=a.val;simp [Nat.mod_eq_of_lt a.isLt]
    exact (apart (id.symm.trans turn)).elim
  · refine ⟨a,true,?_⟩
    intro other
    cases other
    · exact ha
    change cycleStep a 2∈touches r (E.label u)
    rwa [←forward,turn]
  refine ⟨a,false,?_⟩
  intro other
  cases other
  · exact ha
  change cycleStep a (k-2)∈touches r (E.label u)
  rwa [←backward,turn]

theorem closes {n k : Nat} (G : Graph n) (r : Rim G k) (E : Exterior G r)
    (odd : k%2=1) (large : 5≤k) (small : k≤11) (shorter : MissingShorterOdd G k)
    {u v : Fin (n-k)} (left : E.contact u=2) (right : E.contact v=2)
    (paths : ∀ l,2≤l → l≤8 → l%2=0 → Nonempty ((relation E.graph).SimplePath l u v)) :
    G.ContainsCycle 13 := by
  obtain ⟨a,ha,putA⟩ := pair E odd large shorter u left
  obtain ⟨b,hb,putB⟩ := pair E odd large shorter v right
  obtain ⟨x,y,g,gap,parity,link⟩ := arc (⟨k,by omega⟩ : Fin 12) large odd a b ha hb
  have bound := g.isLt
  have length (d : Nat) (h₁ : d≤11) : d+1+(11-d)+1=13 := by omega
  obtain ⟨P⟩ := paths (11-g.val) (by change g.val<k at bound;omega) (by omega) (by omega)
  rcases link with direction|direction
  · have joined := C13ExteriorRimSplice.along_exterior G r E g.isLt (anchor a ha x)
      P.reverse (direction.symm ▸ putB y) (putA x)
    rwa [length g.val (by change g.val<k at bound;omega)] at joined
  have joined := C13ExteriorRimSplice.along_exterior G r E g.isLt (anchor b hb y)
    P (direction.symm ▸ putA x) (putB y)
  rwa [length g.val (by change g.val<k at bound;omega)] at joined

theorem charge {n k m : Nat} (G : Graph n) (r : Rim G k) (E : Exterior G r)
    (f : Fin m ↪ Fin (n-k)) (odd : k%2=1) (large : 5≤k) (small : k≤11)
    (shorter : MissingShorterOdd G k) (avoid : ¬G.ContainsCycle 13) (W : Finset (Fin m))
    (paths : C13ShortMarkedPaths.Routes (relation (E.graph.induced f f.injective)) W) :
    (∑ x∈W,E.contact (f x))≤W.card+1 := by
  classical
  let double := W.filter (fun x=>E.contact (f x)=2)
  have one : double.card≤1 := by
    by_contra! two
    obtain ⟨x,hx,y,hy,apart⟩ := Finset.one_lt_card.mp two
    have route (l : Nat) (lo : 2≤l) (hi : l≤8) (parity : l%2=0) :
        Nonempty ((relation E.graph).SimplePath l (f x) (f y)) := by
      obtain ⟨P⟩ := paths x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 apart l lo hi parity
      exact ⟨RamseyC9.Graph.SimplePath.liftInduced f f.injective P⟩
    exact avoid (closes G r E odd large small shorter (Finset.mem_filter.mp hx).2
      (Finset.mem_filter.mp hy).2 route)
  have each (x : Fin m) (hx : x∈W) : E.contact (f x)≤1+(if x∈double then 1 else 0) := by
    by_cases eq : E.contact (f x)=2
    · simp [double,hx,eq]
    have bound := E.cap odd large shorter (f x)
    simp only [double,Finset.mem_filter,hx,true_and,ite_eq_right eq,Nat.add_zero]
    omega
  have total := Finset.sum_le_sum (s:=W) each
  have exact : W.filter (fun x=>x∈double)=double := by ext x;simp [double]
  rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,←Finset.sum_filter,
    Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,exact] at total
  omega

#print axioms closes
#print axioms charge
end Erdos556External.C13OddRimDoubleContacts
