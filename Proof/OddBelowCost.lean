module
import all OddBelowSupply
namespace Erdos556External.OddBelow
open Erdos556 RamseyC9 EdgeDeficitBudget OddSmallSelection OddLower
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {m : Nat} {c : Col m} {b : Fin 3} {A B W Z X K N : Finset (V m)}

theorem first (eq : m=17) (sym : ∀ x y,c x y=c y x)
    (L : Layout c b A B W Z) (R : Layout c b B A W Z)
    (left : 3*m≤A.card) (right : 3*m≤B.card) (stock : 34≤Z.card) (sz : W.card=35) :
    198≤(missing (colourGraph c sym b)).edgeCountIn W.toList := by
  obtain ⟨v,hv,hit⟩ : ∃ v∈Z,hits c b B v ∨ hits c b A v := by
    by_contra! none
    exact recruit L left (by omega) (by omega) (fun w h=>(none w h).2) (fun w h=>(none w h).1)
  let M := missing (colourGraph c sym b)
  have both {P Q : Finset (V m)} (layout : Layout c b P Q W Z) (rev : Layout c b Q P W Z)
      (big : 3*m≤P.card) (wide : 3*m≤Q.card) (found : hits c b Q v) :
      198≤M.edgeCountIn W.toList := by
    obtain ⟨U,hU,size,_,seen⟩ := force layout big (by omega) v (layout.sub hv) found
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0<U.card by omega)
    obtain ⟨T,hT,more,_,look⟩ := force rev wide (by omega) w (layout.sub (hU hw)) (seen _ hw)
    have disj : Disjoint U T := Finset.disjoint_left.mpr fun x hx hy=>
      layout.only x (layout.sub (hU hx)) (look x hy) (seen x hx)
    obtain ⟨u,hu,least⟩ := Finset.exists_min_image U (M.degreeIn W.toList)
      (Finset.card_pos.mp (show 0<U.card by omega))
    have high (t : V m) (ht : t∈T) : 33-M.degreeIn W.toList u≤M.degreeIn W.toList t := by
      have cost := pair sym layout _ _ (layout.sub (hT ht)) (layout.sub (hU hu))
        (look _ ht) (seen _ hu)
      change W.card≤M.degreeIn W.toList t+M.degreeIn W.toList u+2 at cost
      omega
    have sum := rows M (hU.trans layout.sub) (hT.trans layout.sub) disj least high
    have g := Nat.mul_le_mul_right (M.degreeIn W.toList u) (show 12≤U.card by omega)
    have f := Nat.mul_le_mul_right (33-M.degreeIn W.toList u) (show 12≤T.card by omega)
    omega
  exact hit.elim (both L R left right) (both R L right left)

theorem cost (sym : ∀ x y,c x y=c y x) (L : Layout c b A B W Z)
    (routes : Routes c b B X) (inside : X⊆W)
    (x y : V m) (hx : x∈X) (hy : y∈X) (diff : x≠y)
    (sub : K⊆N) (little : N⊆W \ X)
    (near : ∀ w∈W,w∉X→hits c b X w→w∈N) (no : ∀ z∈K,∀ w∈N,z≠w→c z w≠b)
    {k : Nat} (many : k≤K.card) :
    2*(W.card-1)+2*(W.card-2)+k*(N.card-1) ≤
      2*(missing (colourGraph c sym b)).edgeCountIn W.toList+4*N.card := by
  let M := missing (colourGraph c sym b)
  have ind : indep c b X := by
    intro u hu v hv ne e
    obtain ⟨t,ht,a,ha,f,g,d⟩ := routes _ hu _ hv ne
    exact d (L.agree _ (inside hu) _ (inside hv) ne e _ ht _ ha f g)
  have extra (v : V m) (hv : v∈X) (T : Finset (V m)) (inT : T⊆W) (away : v∉T) :
      T.card≤M.degreeIn T.toList v+N.card := by
    have h : T⊆T.filter (M.Adj v) ∪ N := by
      intro w hw
      have ne : v≠w := fun e=>away (e.symm ▸ hw)
      by_cases e : c v w=b
      · exact Finset.mem_union_right _ (near _ (inT hw) (fun k=>ind _ hv _ k ne e)
          ⟨_,hv,(sym _ _).trans e⟩)
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw,ne,fun g=>e g.2⟩)
    rw [degree_card]
    exact (Finset.card_le_card h).trans (Finset.card_union_le _ _)
  let U := W.erase x
  let T := U.erase y
  have yu : y∈U := Finset.mem_erase.mpr ⟨diff.symm,inside hy⟩
  have cU : U.card=W.card-1 := Finset.card_erase_of_mem (inside hx)
  have cT : T.card=W.card-2 := by
    unfold T
    rw [Finset.card_erase_of_mem yu,cU]
    omega
  have up := extra _ hx U (Finset.erase_subset _ _) (by simp [U])
  have next := extra _ hy T ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) (by simp [T])
  have p : M.degreeIn U.toList x+M.edgeCountIn U.toList=M.edgeCountIn W.toList :=
    peel_out M W _ (inside hx)
  have q : M.degreeIn T.toList y+M.edgeCountIn T.toList=M.edgeCountIn U.toList := peel_out M U _ yu
  have nT : N⊆T := by
    intro w hw
    obtain ⟨a,d⟩ := Finset.mem_sdiff.mp (little hw)
    exact Finset.mem_erase.mpr ⟨fun e=>d (e.symm ▸ hy),Finset.mem_erase.mpr ⟨fun e=>d (e.symm ▸ hx),a⟩⟩
  have miss (z : V m) (hz : z∈K) : N.card-1≤M.degreeIn T.toList z := by
    rw [←Finset.card_erase_of_mem (sub hz)]
    refine row M _ ((Finset.erase_subset _ _).trans nT) ?_
    intro w hw
    obtain ⟨ne,h⟩ := Finset.mem_erase.mp hw
    exact ⟨ne.symm,fun e=>no _ hz _ h ne.symm e.2⟩
  have paid := (Nat.mul_le_mul_right _ many).trans (single M (sub.trans nT) miss)
  change 2*(W.card-1)+2*(W.card-2)+k*(N.card-1)≤2*M.edgeCountIn W.toList+4*N.card
  omega

#print axioms cost
#print axioms first
end Erdos556External.OddBelow
