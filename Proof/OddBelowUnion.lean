module
import all OddBelowSpokes
namespace Erdos556External.OddBelow
open Erdos556 RamseyC9 EdgeDeficitBudget OddSmallSelection OddLower
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {m : Nat} {c : Col m} {b : Fin 3} {A B W Z X : Finset (V m)}

theorem one_shore (eq : m=17) (sym : ∀ x y,c x y=c y x)
    (L : Layout c b A B W Z) (Q : Returns c b W B)
    (wide : 50≤A.card ∨ (49≤A.card ∧ ∃ u∈W,u∉Z ∧ Double c b B u))
    (large : 49≤B.card) (size : 36≤W.card) (stock : Z.card=36)
    (cap : (missing (colourGraph c sym b)).edgeCountIn W.toList≤95+(Z.filter (hits c b B)).card)
    (rowBound : ∀ x∈B,(colourGraph c sym b).degreeIn W.toList x<(Z.filter (hits c b B)).card)
    (has : (Z.filter (hits c b B)).Nonempty) : False := by
  let S := Z.filter (hits c b B)
  obtain ⟨x,hx⟩ := has
  obtain ⟨xZ,a,ha,e⟩ := Finset.mem_filter.mp hx
  have small := rowBound _ ha
  have diff : ∃ y∈Z,∃ d∈B,c y d=b ∧ a≠d := by
    by_contra none
    apply Nat.not_le_of_lt small
    refine row _ _ ((show S⊆Z from Finset.filter_subset _ _).trans L.sub) ?_
    intro w hw
    obtain ⟨wZ,t,ht,f⟩ := Finset.mem_filter.mp hw
    have same : a=t := Classical.byContradiction (fun d=>none ⟨_,wZ,_,ht,f,d⟩)
    have ne : a≠w := fun k=>L.outside _ (L.sub wZ) (Finset.mem_union_right _ (k ▸ ha))
    exact ⟨ne,(sym _ _).trans (same.symm ▸ f)⟩
  obtain ⟨y,yZ,d,hd,f,ne⟩ := diff
  have xy : x≠y := fun h=>ne (L.simple x xZ _ (Finset.mem_union_right _ ha)
    _ (Finset.mem_union_right _ hd) e (h.symm ▸ f))
  have marked : ∀ z∈({x,y} : Finset (V m)),hits c b B z := by
    simp only [Finset.forall_mem_insert]
    exact ⟨⟨_,ha,e⟩,by simpa using (show hits c b B y from ⟨_,hd,f⟩)⟩
  have paths : Routes c b B {x,y} := by
    intro v hv w hw vw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv hw
    rcases hv with i|i <;> rcases hw with j|j
    · exact (vw (i.trans j.symm)).elim
    · exact ⟨_,ha,_,hd,i.symm ▸ e,j.symm ▸ f,ne⟩
    · exact ⟨_,hd,_,ha,i.symm ▸ f,j.symm ▸ e,ne.symm⟩
    exact (vw (i.trans j.symm)).elim
  have finish {T : Finset (V m)} (r : Routes c b B T) (sub : T⊆W)
      (mark : ∀ z∈T,hits c b B z) (xT : x∈T) (yT : y∈T)
      (lo : 3*m+1≤T.card+A.card) (hi : 2*m+4+T.card≤B.card) (over : (Z∩T).card≤2) : False := by
    obtain ⟨K,N,kz,kn,nw,cnt,near,no,out⟩ := supply L Q r sub mark lo hi
    have bound := cost sym L r sub x y xT yT xy kn nw near no (show 13≤K.card by omega)
    have n := Finset.card_le_card kn
    have sep : Disjoint K S := Finset.disjoint_left.mpr
      (fun _ h k=>out _ h (Finset.mem_filter.mp k).2)
    have h := Finset.card_le_card (Finset.union_subset kz (show S⊆Z from Finset.filter_subset _ _))
    rw [Finset.card_union_of_disjoint sep] at h
    change (missing (colourGraph c sym b)).edgeCountIn W.toList≤95+S.card at cap
    omega
  rcases wide with h|⟨h,u,hu,rare,full⟩
  · refine finish paths (Finset.insert_subset (L.sub xZ) (Finset.singleton_subset_iff.mpr (L.sub yZ))) marked (by simp) (by simp)
      (by simp [xy];omega) (by simp [xy];omega) ?_
    exact (Finset.card_le_card Finset.inter_subset_right).trans (by simp [xy])
  have ux : u≠x := fun i=>rare (i.symm ▸ xZ)
  have uy : u≠y := fun i=>rare (i.symm ▸ yZ)
  refine finish (add_double _ full marked paths) (Finset.insert_subset hu (Finset.insert_subset (L.sub xZ) (Finset.singleton_subset_iff.mpr (L.sub yZ)))) ?_
    (by simp) (by simp) (by simp [ux,uy,xy];omega) (by simp [ux,uy,xy];omega) ?_
  · obtain ⟨t,ht,f,_⟩ := full u
    intro z hz
    rcases Finset.mem_insert.mp hz with q|q
    · rw [q];exact ⟨_,ht,f⟩
    exact marked _ q
  have sub : Z∩{u,x,y}⊆({x,y} : Finset (V m)) := by
    intro w hw
    obtain ⟨k,j⟩ := Finset.mem_inter.mp hw
    exact (Finset.mem_insert.mp j).resolve_left (fun same=>rare (same ▸ k))
  exact (Finset.card_le_card sub).trans (by simp [xy])

#print axioms one_shore
end Erdos556External.OddBelow
