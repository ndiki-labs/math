module
import all OddLowerLong
namespace Erdos556External.OddLower
open Erdos556 RamseyC9 EdgeDeficitBudget OddSmallSelection
open OddFixedActualLayerStop188 BipartiteLayerTransport
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {m : Nat} {c : Col m} {b : Fin 3} {A B W Z : Finset (V m)}

theorem peel_out (G : Graph (8*m+1)) (U : Finset (V m)) (x : V m) (hx : x∈U) :
    G.degreeIn (U.erase x).toList x+G.edgeCountIn (U.erase x).toList=G.edgeCountIn U.toList := by
  have nd : (x::(U.erase x).toList).Nodup :=
    List.nodup_cons.mpr ⟨by simp,(U.erase x).nodup_toList⟩
  have perm : (x::(U.erase x).toList).Perm U.toList := by
    apply (List.perm_ext_iff_of_nodup nd U.nodup_toList).mpr
    intro y
    by_cases eq : y=x
    · simp [eq,hx]
    simp [eq]
  rw [←G.edgeCountIn_perm perm]
  simp [Graph.edgeCountIn]

theorem gap (sym : ∀ x y,c x y=c y x) (U K : Finset (V m)) (v : V m)
    (inside : v∈U) (size : U.card=37) (sub : K⊆U) (many : 14≤K.card) (out : v∉K)
    (touch : ∀ z∈K,c z v=b)
    (block : ∀ z∈K,∀ w∈U,z≠w→w≠v→c w v=b→c z w≠b) :
    96≤(missing (colourGraph c sym b)).edgeCountIn U.toList := by
  let G := colourGraph c sym b
  let M := missing G
  let N := U.filter (G.Adj v)
  have deg : G.degreeIn U.toList v=N.card := degree_card G U v
  have part := degrees_partition G U.toList v
  have set : U.toList.toFinset.filter (fun w=>v≠w) = U.erase v := by
    ext w
    simp only [Finset.mem_filter,List.mem_toFinset,Finset.mem_toList,Finset.mem_erase]
    exact ⟨fun h=>⟨h.2.symm,h.1⟩,fun h=>⟨h.2,h.1.symm⟩⟩
  rw [←U.nodup_toList.card_eq_countP (P:=fun w=>v≠w),set,Finset.card_erase_of_mem inside,deg] at part
  change N.card+M.degreeIn U.toList v=U.card-1 at part
  have cost (z : V m) (hz : z∈K) : N.card-1≤M.degreeIn U.toList z := by
    have cap : N.card-1≤(N.erase z).card := by
      by_cases h : z∈N
      · rw [Finset.card_erase_of_mem h]
      rw [Finset.erase_eq_of_notMem h]
      omega
    refine cap.trans (row M z ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _)) ?_)
    intro w hw
    obtain ⟨d,h⟩ := Finset.mem_erase.mp hw
    have all : w∈U ∧ G.Adj v w := Finset.mem_filter.mp h
    exact ⟨d.symm,fun e=>block _ hz _ all.1 d.symm all.2.1.symm ((sym w v).trans all.2.2) e.2⟩
  have sep : Disjoint K {v} := by simpa using out
  have f : ∀ x∈({v} : Finset (V m)), M.degreeIn U.toList v≤M.degreeIn U.toList x := by simp
  have total := rows M sub (Finset.singleton_subset_iff.mpr inside) sep cost f
  rw [Finset.card_singleton,one_mul] at total
  have lower := Nat.mul_le_mul_right (N.card-1) many
  change 96≤M.edgeCountIn U.toList
  have all : 14≤N.card := by
    exact many.trans (Finset.card_le_card (by
      intro w hw
      exact Finset.mem_filter.mpr ⟨sub hw,fun h=>out (h.symm ▸ hw),(sym v w).trans (touch _ hw)⟩))
  omega

theorem alone (eq : m=18) (sym : ∀ x y,c x y=c y x)
    (L : Layout c b A B W Z) (R : Layout c b B A W Z)
    (wide : 3*m≤A.card) (large : 3*m-1≤B.card) (size : W.card=38) (stock : 37≤Z.card)
    (none : ∀ v∈W,¬hits c b B v)
    (u : V m) (hu : u∈W) (rare : u∉Z) (double : ∀ y : V m,∃ t∈A,c u t=b ∧ t≠y)
    (long : ∀ z∈W,∀ w∈W,∀ v∈W,u≠z→u≠w→u≠v→z≠w→z≠v→w≠v→
      ∀ t∈A,∀ a∈A,c u t=b→c v a=b→c u z=b→c z w=b→c w v=b→t=a)
    (budget : (missing (colourGraph c sym b)).edgeCountIn W.toList≤95+(lit c b A B Z).card) :
    False := by
  let M := missing (colourGraph c sym b)
  let S := lit c b A B Z
  let U := W.erase u
  have sub : Z⊆U := fun w hw=>Finset.mem_erase.mpr ⟨fun e=>rare (e ▸ hw),L.sub hw⟩
  have inS (w : V m) (hw : w∈S) : w∈Z ∧ hits c b A w := by
    obtain ⟨h,k⟩ := Finset.mem_filter.mp hw
    exact ⟨h,k.resolve_right (none _ (L.sub h))⟩
  have cost : S.card≤M.degreeIn U.toList u := by
    refine row M _ ((show S⊆Z from Finset.filter_subset _ _).trans sub) ?_
    intro w hw
    obtain ⟨h,y,hy,e⟩ := inS _ hw
    have ne : u≠w := fun same=>rare (same.symm ▸ h)
    obtain ⟨t,ht,f,d⟩ := double y
    exact ⟨ne,fun g=>d (R.agree _ hu _ (L.sub h) ne g.2 _ ht _ hy f e)⟩
  have has : (Z.filter fun w=>hits c b A w).Nonempty := by
    by_contra no
    exact recruit L wide (by omega) (by omega)
      (fun w hw k=>no ⟨w,Finset.mem_filter.mpr ⟨hw,k⟩⟩) (fun _ h=>none _ (L.sub h))
  obtain ⟨v,hv,⟨a,ha,edge⟩,K,inK,kSize,near⟩ :=
    common R large (by omega) none _ hu rare double has
  obtain ⟨t,ht,ut,d⟩ := double a
  have block (z : V m) (hz : z∈K) (w : V m) (hw : w∈U) (zw : z≠w) (wv : w≠v)
      (f : c w v=b) (g : c z w=b) : False := by
    obtain ⟨zv,zu,_⟩ := near _ hz
    obtain ⟨uz,zW⟩ := Finset.mem_erase.mp (sub (inK hz))
    obtain ⟨uw,wW⟩ := Finset.mem_erase.mp hw
    obtain ⟨uv,vW⟩ := Finset.mem_erase.mp (sub hv)
    exact d (long _ zW _ wW _ vW uz.symm uw.symm uv.symm zw zv wv _ ht _ ha ut edge
      ((sym u z).trans zu) g f)
  have vout : v∉K := fun h=>(near _ h).1 rfl
  have len : U.card=37 := by unfold U;rw [Finset.card_erase_of_mem hu,size]
  have count : 96≤M.edgeCountIn U.toList :=
    gap sym U K v (sub hv) len (inK.trans sub) (by omega) vout (fun _ h=>(near _ h).2.2) block
  have part := peel_out M W u hu
  change M.degreeIn U.toList u+M.edgeCountIn U.toList=M.edgeCountIn W.toList at part
  change M.edgeCountIn W.toList≤95+S.card at budget
  omega

#print axioms alone
end Erdos556External.OddLower
