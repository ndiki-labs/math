module
import all OddBelowSpokes
namespace Erdos556External.OddNext
open Erdos556 RamseyC9 EdgeDeficitBudget OddSmallSelection OddLower
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {m : Nat} {c : Col m} {b : Fin 3} {A B W Z X K N : Finset (V m)}

theorem first (eq : m=16) (sym : ∀ x y,c x y=c y x)
    (L : Layout c b A B W Z) (R : Layout c b B A W Z)
    (left : 3*m≤A.card) (right : 3*m≤B.card) (stock : 32≤Z.card) (sz : W.card=33) :
    171≤(missing (colourGraph c sym b)).edgeCountIn W.toList := by
  obtain ⟨v,hv,hit⟩ : ∃ v∈Z,hits c b B v ∨ hits c b A v := by
    by_contra! none
    exact recruit L left (by omega) (by omega) (fun w h=>(none w h).2) (fun w h=>(none w h).1)
  let M := missing (colourGraph c sym b)
  have both {P Q : Finset (V m)} (layout : Layout c b P Q W Z) (rev : Layout c b Q P W Z)
      (big : 3*m≤P.card) (wide : 3*m≤Q.card) (found : hits c b Q v) :
      171≤M.edgeCountIn W.toList := by
    obtain ⟨U,hU,size,_,seen⟩ := force layout big (by omega) v (layout.sub hv) found
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0<U.card by omega)
    obtain ⟨T,hT,more,_,look⟩ := force rev wide (by omega) w (layout.sub (hU hw)) (seen _ hw)
    have disj : Disjoint U T := Finset.disjoint_left.mpr fun x hx hy=>
      layout.only x (layout.sub (hU hx)) (look x hy) (seen x hx)
    obtain ⟨u,hu,least⟩ := Finset.exists_min_image U (M.degreeIn W.toList)
      (Finset.card_pos.mp (show 0<U.card by omega))
    have high (t : V m) (ht : t∈T) : 31-M.degreeIn W.toList u≤M.degreeIn W.toList t := by
      have cost := pair sym layout _ _ (layout.sub (hT ht)) (layout.sub (hU hu))
        (look _ ht) (seen _ hu)
      change W.card≤M.degreeIn W.toList t+M.degreeIn W.toList u+2 at cost
      omega
    have sum := rows M (hU.trans layout.sub) (hT.trans layout.sub) disj least high
    have g := Nat.mul_le_mul_right (M.degreeIn W.toList u) (show 11≤U.card by omega)
    have f := Nat.mul_le_mul_right (31-M.degreeIn W.toList u) (show 11≤T.card by omega)
    omega
  exact hit.elim (both L R left right) (both R L right left)

#print axioms first
end Erdos556External.OddNext
