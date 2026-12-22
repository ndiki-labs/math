module
import all OddBelowCost
namespace Erdos556External.OddBelow
open Erdos556 RamseyC9 EdgeDeficitBudget OddSmallSelection OddLower
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {m : Nat} {c : Col m} {b : Fin 3} {A B W Z X : Finset (V m)}

def Double (c : Col m) (b : Fin 3) (B : Finset (V m)) (u : V m) :=
  ∀ y : V m,∃ t∈B,c u t=b ∧ t≠y

theorem add_double (u : V m) (full : Double c b B u) (mark : ∀ x∈X,hits c b B x)
    (old : Routes c b B X) : Routes c b B (insert u X) := by
  intro x hx y hy ne
  rcases Finset.mem_insert.mp hx with h|h <;> rcases Finset.mem_insert.mp hy with g|g
  · exact (ne (h.trans g.symm)).elim
  · obtain ⟨a,ha,ya⟩ := mark _ g
    obtain ⟨t,ht,ut,k⟩ := full a
    exact ⟨_,ht,_,ha,h.symm ▸ ut,ya,k⟩
  · obtain ⟨a,ha,xa⟩ := mark _ h
    obtain ⟨t,ht,ut,k⟩ := full a
    exact ⟨_,ha,_,ht,xa,g.symm ▸ ut,k.symm⟩
  exact old _ h _ g ne

theorem duo (L : Layout c b A B W Z) (Q : Returns c b W B)
    (wide : 3*m-1≤A.card) (large : 2*m+6≤B.card)
    (u : V m) (hu : u∈W) (rare : u∉Z) (full : Double c b B u)
    (v : V m) (hv : v∈Z) (hit : hits c b B v) :
    ∃ K N : Finset (V m),K⊆Z ∧ K⊆N ∧ N⊆W \ {u,v} ∧
      Z.card≤K.card+(m+5) ∧
      (∀ w∈W,w∉({u,v} : Finset (V m))→hits c b {u,v} w→w∈N) ∧
      (∀ z∈K,∀ w∈N,z≠w→c z w≠b) ∧
      (∀ z∈K,¬hits c b B z) ∧ Routes c b B {u,v} := by
  have uv : u≠v := fun e=>rare (e.symm ▸ hv)
  have routes : Routes c b B {u,v} := by
    apply add_double u full
    · simpa using hit
    simp [Routes]
  obtain ⟨a,ha,e,_⟩ := full u
  have mark : ∀ x∈({u,v} : Finset (V m)),hits c b B x := by
    simp only [Finset.forall_mem_insert]
    exact ⟨⟨_,ha,e⟩,by simpa using hit⟩
  have sub : ({u,v} : Finset (V m))⊆W := Finset.insert_subset hu (Finset.singleton_subset_iff.mpr (L.sub hv))
  obtain ⟨K,N,k1,k2,k3,hs,n,h,r⟩ := supply L Q routes sub mark (by simp [uv];omega)
    (by simp [uv];omega)
  have one : (Z∩{u,v}).card≤1 := by
    have sub' : Z∩{u,v}⊆({v} : Finset (V m)) := by
      intro w hw
      obtain ⟨h,k⟩ := Finset.mem_inter.mp hw
      exact (Finset.mem_insert.mp k).resolve_left (fun f=>rare (f ▸ h))
    simpa using Finset.card_le_card sub'
  exact ⟨K,N,k1,k2,k3,by omega,n,h,r,routes⟩

theorem no_duo (eq : m=17) (sym : ∀ x y,c x y=c y x) (L : Layout c b A B W Z)
    (Q : Returns c b W B) (wide : 50≤A.card) (large : 49≤B.card)
    (size : W.card=37) (stock : Z.card=36)
    (u : V m) (hu : u∈W) (rare : u∉Z) (full : Double c b B u)
    (cap : (missing (colourGraph c sym b)).edgeCountIn W.toList≤131) :
    ∀ v∈Z,¬hits c b B v := by
  intro v hv hit
  obtain ⟨K,N,_,kn,nw,cnt,near,no,_,routes⟩ :=
    duo L Q (by omega) (by omega) _ hu rare full _ hv hit
  have bound := cost sym L routes (show ({u,v} : Finset (V m))⊆W from Finset.insert_subset hu (Finset.singleton_subset_iff.mpr (L.sub hv)))
    u v (by simp) (by simp) (fun e=>rare (e.symm ▸ hv)) kn nw near no (show 14≤K.card by omega)
  have h := Finset.card_le_card kn
  omega

theorem small_duo (eq : m=17) (sym : ∀ x y,c x y=c y x) (L : Layout c b A B W Z)
    (Q : Returns c b W B) (wide : 50≤A.card) (large : 49≤B.card)
    (size : W.card=36) (stock : Z.card=35)
    (u : V m) (hu : u∈W) (rare : u∉Z) (full : Double c b B u)
    (has : (Z.filter (hits c b B)).Nonempty)
    (budget : (missing (colourGraph c sym b)).edgeCountIn W.toList≤109+(Z.filter (hits c b B)).card) :
    False := by
  let M := missing (colourGraph c sym b)
  let S := Z.filter (hits c b B)
  change M.edgeCountIn W.toList≤109+S.card at budget
  have inS : S⊆Z := Finset.filter_subset _ _
  have get (v : V m) (hv : v∈S) : hits c b B v := (Finset.mem_filter.mp hv).2
  have rowCost (v : V m) (hv : v∈S) :
      121≤M.edgeCountIn W.toList ∧ S.card≤22 ∧ S.card-3≤M.degreeIn W.toList v ∧
      ∃ K : Finset (V m), K⊆W ∧ 13≤K.card ∧ Disjoint K S ∧ ∀ z∈K,12≤M.degreeIn W.toList z := by
    obtain ⟨K,N,kz,kn,nw,cnt,near,no,out,routes⟩ :=
      duo L Q (by omega) (by omega) _ hu rare full _ (inS hv) (get _ hv)
    have sub : ({u,v} : Finset (V m))⊆W := Finset.insert_subset hu (Finset.singleton_subset_iff.mpr (L.sub (inS hv)))
    have bound := cost sym L routes sub u v (by simp) (by simp)
      (fun e=>rare (e.symm ▸ inS hv)) kn nw near no (show 13≤K.card by omega)
    change 2*(W.card-1)+2*(W.card-2)+13*(N.card-1)≤2*M.edgeCountIn W.toList+4*N.card at bound
    have h := Finset.card_le_card kn
    have disj : Disjoint K S := Finset.disjoint_left.mpr (fun _ k s=>out _ k (get _ s))
    have cap := Finset.card_le_card (Finset.union_subset kz inS)
    rw [Finset.card_union_of_disjoint disj] at cap
    have n : N.card≤15 := by omega
    have cover : S⊆insert v ((W.filter (M.Adj v)) ∪ (N \ K)) := by
      intro w hw
      have a := L.sub (inS hw)
      by_cases same : w=v
      · exact Finset.mem_insert.mpr (.inl same)
      refine Finset.mem_insert.mpr (.inr ?_)
      by_cases edge : c w v=b
      · have off : w∉({u,v} : Finset (V m)) := by
          simp [same,show w≠u from fun e=>rare (e ▸ inS hw)]
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨near _ a off ⟨_,by simp,edge⟩,
          fun k=>out _ k (get _ hw)⟩)
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨a,Ne.symm same,
        fun e=>edge ((sym _ _).trans e.2)⟩)
    have cst := Finset.card_le_card cover
    have high := Finset.card_insert_le v ((W.filter (M.Adj v)) ∪ (N \ K))
    have cost' := Finset.card_union_le (W.filter (M.Adj v)) (N \ K)
    rw [Finset.card_sdiff_of_subset kn,←degree_card] at cost'
    have p : S.card-3≤M.degreeIn W.toList v := by
      rw [degree_card] at cost' ⊢
      omega
    refine ⟨by omega,by omega,p,K,kz.trans L.sub,by omega,disj,?_⟩
    intro z hz
    have lower : 12≤(K.erase z).card := by rw [Finset.card_erase_of_mem hz];omega
    refine lower.trans (row M _ ((Finset.erase_subset _ _).trans (kz.trans L.sub)) ?_)
    intro w hw
    obtain ⟨e,k⟩ := Finset.mem_erase.mp hw
    exact ⟨e.symm,fun g=>no _ hz _ (kn k) e.symm g.2⟩
  obtain ⟨v,hv⟩ := has
  obtain ⟨floor,roof,_,K,kW,nK,sep,miss⟩ := rowCost v hv
  have both := rows M kW (inS.trans L.sub) sep miss (fun w hw=>(rowCost _ hw).2.2.1)
  have prod := Nat.mul_le_mul (show 12≤S.card by omega) (show 9≤S.card-3 by omega)
  omega

#print axioms no_duo
#print axioms small_duo
end Erdos556External.OddBelow
