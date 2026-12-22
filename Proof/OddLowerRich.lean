module
import all OddLowerGrow
namespace Erdos556External.OddLower
open Erdos556 RamseyC9 EdgeDeficitBudget OddSmallSelection
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {m : Nat} {c : Col m} {b : Fin 3} {A B W Z : Finset (V m)}

theorem rich (eq : m=18) (sym : ∀ x y,c x y=c y x) (L : Layout c b A B W Z)
    (wide : 3*m≤A.card) (large : 3*m-1≤B.card) (size : W.card=38) (stock : 37≤Z.card)
    (v : V m) (hv : v∈W) (touch : hits c b B v)
    (budget : (missing (colourGraph c sym b)).edgeCountIn W.toList≤95+(lit c b A B Z).card) :
    False := by
  let M := missing (colourGraph c sym b)
  let S := lit c b A B Z
  let X := Z.filter fun x=>hits c b A x
  let Y := Z.filter fun y=>hits c b B y
  change M.edgeCountIn W.toList≤95+S.card at budget
  have sizeZ := Finset.card_le_card L.sub
  have sizeS := Finset.card_le_card (show S⊆Z from Finset.filter_subset _ _)
  have paid := offset L wide large (by omega) W.toList (by simp) sym v hv touch
  rw [show Nat.choose (m-5) 2=78 by rw [eq];decide] at paid
  change W.card-2+78≤M.edgeCountIn W.toList at paid
  obtain ⟨P,subP,nP,_,hitsP⟩ := force_adj L wide (by omega) v hv touch
  obtain ⟨U,subU,nU⟩ := Finset.exists_subset_card_eq (show 14≤P.card by omega)
  have xin : X⊆W := (Finset.filter_subset _ _).trans L.sub
  have yin : Y⊆W := (Finset.filter_subset _ _).trans L.sub
  have inX : U⊆X := fun x hx=>Finset.mem_filter.mpr ⟨subP (subU hx),(hitsP _ (subU hx)).1⟩
  have inW := inX.trans xin
  have get (x : V m) (hx : x∈X) : hits c b A x := (Finset.mem_filter.mp hx).2
  have outside (x : V m) (hx : x∈X) : v≠x := fun e=>L.only v hv touch (e.symm ▸ get _ hx)
  have blocked (x : V m) (hx : x∈U) (y : V m) (hy : y∈X) (ne : x≠y) : M.Adj x y := by
    have e := (hitsP _ (subU hx)).2
    exact ⟨ne,fun h=>L.avoid _ hv touch _ (inW hx) _ (xin hy) (outside _ (inX hx))
      (outside _ hy) ne ((sym v x).trans e) (get _ hy) h.2⟩
  have lower (x : V m) (hx : x∈U) : X.card-1≤M.degreeIn W.toList x := by
    rw [←Finset.card_erase_of_mem (inX hx)]
    refine row M x ((Finset.erase_subset _ _).trans xin) ?_
    intro y hy
    obtain ⟨d,h⟩ := Finset.mem_erase.mp hy
    exact blocked _ hx _ h d.symm
  have nX := Finset.card_le_card inX
  have few : Y.card≤3 := by
    by_contra! bad
    obtain ⟨T,subT,nT⟩ := Finset.exists_subset_card_eq (show 4≤Y.card by omega)
    obtain ⟨u,hu,least⟩ := Finset.exists_min_image U (M.degreeIn W.toList)
      (Finset.card_pos.mp (show 0<U.card by omega))
    have sep : Disjoint U T := Finset.disjoint_left.mpr (fun _ h k=>
      L.only _ (yin (subT k)) (Finset.mem_filter.mp (subT k)).2 (get _ (inX h)))
    have right (y : V m) (hy : y∈T) : 36-M.degreeIn W.toList u≤M.degreeIn W.toList y := by
      have f := pair sym L y u (yin (subT hy)) (inW hu)
        (Finset.mem_filter.mp (subT hy)).2 (get _ (inX hu))
      change W.card≤M.degreeIn W.toList y+M.degreeIn W.toList u+2 at f
      omega
    have edge := rows M inW (subT.trans yin) sep least right
    rw [nU,nT] at edge
    have bound := lower _ hu
    omega
  have cover : S⊆X∪Y := by
    intro x hx
    obtain ⟨a,d⟩ := Finset.mem_filter.mp hx
    rcases d with d|d
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨a,d⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨a,d⟩)
  have bound := (Finset.card_le_card cover).trans (Finset.card_union_le X Y)
  have right (y : V m) (hy : y∈X \ U) : 14≤M.degreeIn W.toList y := by
    obtain ⟨h,k⟩ := Finset.mem_sdiff.mp hy
    rw [←nU]
    exact row M y inW (fun x hx=>M.symmetric (blocked _ hx _ h (fun e=>k (e ▸ hx))))
  have sep : Disjoint U (X \ U) := Finset.disjoint_left.mpr (fun _ h k=>(Finset.mem_sdiff.mp k).2 h)
  have total := rows M inW (Finset.sdiff_subset.trans xin) sep lower right
  rw [Finset.card_sdiff_of_subset inX,nU] at total
  omega

#print axioms rich
end Erdos556External.OddLower
