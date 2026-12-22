module
import all OddBelowRows
namespace Erdos556External.OddBelow
open Erdos556 RamseyC9 EdgeDeficitBudget OddSmallSelection OddLower
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {m : Nat} {c : Col m} {b : Fin 3} {A B W Z X Y : Finset (V m)}

private theorem recruitLarge (L : Layout c b A B W Z)
    (X Y T : Finset (V m)) (wide : 3*m+1≤X.card) (large : 2*m+4≤Y.card) (stock : m+5≤T.card)
    (xI : indep c b X) (yI : indep c b Y) (sep : ∀ x∈X,x∉Y)
    (out : ∀ w∈T,w∉X∪Y) (few : ∀ w∈T,sparse c b (X∪Y) w) : False := by
  apply OddSmallWitnessFrame.impossible (m:=m) L.enough c L.sym b L.free X.toList Y.toList T.toList
    X.nodup_toList Y.nodup_toList T.nodup_toList
  · rw [Finset.length_toList];exact wide
  · rw [Finset.length_toList];exact large
  · rw [Finset.length_toList];exact stock
  · simpa only [Finset.mem_toList,indep] using xI
  · simpa only [Finset.mem_toList,indep] using yI
  · simp only [Finset.mem_toList]
    exact fun x hx y hy eq=>sep x hx (eq.symm ▸ hy)
  · simpa only [List.mem_append,Finset.mem_toList,Finset.mem_union] using out
  simpa only [List.mem_append,Finset.mem_toList,sparse,Finset.mem_union] using few

def Returns (c : Col m) (b : Fin 3) (W B : Finset (V m)) :=
  ∀ x∈W,∀ z∈W,∀ w∈W,∀ y∈W,x≠z→x≠w→x≠y→z≠w→z≠y→w≠y→
    ∀ t∈B,∀ a∈B,c x t=b→c y a=b→c x z=b→c z w=b→c w y=b→t=a

def Routes (c : Col m) (b : Fin 3) (B X : Finset (V m)) :=
  ∀ x∈X,∀ y∈X,x≠y→∃ t∈B,∃ a∈B,c x t=b ∧ c y a=b ∧ t≠a

theorem leave (L : Layout c b A B W Z) (routes : Routes c b B X)
    (inside : X⊆W) (mark : ∀ x∈X,hits c b B x) (wide : 3*m+1≤X.card+A.card)
    (large : 2*m+4+X.card≤B.card)
    (T : Finset (V m)) (sub : T⊆Z \ X)
    (one : ∀ z∈T,sparse c b X z) (clear : ∀ z∈T,hits c b X z→¬hits c b A z) :
    T.card<m+5 := by
  have inde : indep c b X := by
    intro x hx y hy ne e
    obtain ⟨t,ht,a,ha,f,g,d⟩ := routes _ hx _ hy ne
    exact d (L.agree _ (inside hx) _ (inside hy) ne e _ ht _ ha f g)
  let f := fun x=>if h : hits c b B x then Classical.choose h else x
  have target (x : V m) (h : x∈X) : f x∈B ∧ c x (f x)=b := by
    have k := mark _ h
    unfold f
    rw [dif_pos k]
    exact Classical.choose_spec k
  let D := X.image f
  have cost : D.card≤X.card := Finset.card_image_le
  have apart : Disjoint X A := Finset.disjoint_left.mpr
    (fun _ h a=>L.outside _ (inside h) (Finset.mem_union_left _ a))
  by_contra! stock
  refine recruitLarge L (X∪A) (B \ D) T ?_ ?_ stock ?_ ?_ ?_ ?_ ?_
  · rw [Finset.card_union_of_disjoint apart];exact wide
  · have h := Finset.card_le_card (show B⊆(B \ D)∪D by
      intro v hv
      by_cases k : v∈D
      · exact Finset.mem_union_right _ k
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv,k⟩))
    have p := Finset.card_union_le (B \ D) D
    omega
  · intro x hx y hy ne e
    rcases Finset.mem_union.mp hx with h|h <;> rcases Finset.mem_union.mp hy with k|k
    · exact inde _ h _ k ne e
    · exact L.only _ (inside h) (mark _ h) ⟨_,k,e⟩
    · exact L.only _ (inside k) (mark _ k) ⟨_,h,(L.sym _ _).trans e⟩
    exact L.left _ h _ k ne e
  · exact fun _ h _ k=>L.right _ (Finset.mem_sdiff.mp h).1 _ (Finset.mem_sdiff.mp k).1
  · intro x hx k
    rcases Finset.mem_union.mp hx with h|h
    · exact L.outside _ (inside h) (Finset.mem_union_right _ (Finset.mem_sdiff.mp k).1)
    exact L.apart _ h (Finset.mem_sdiff.mp k).1
  · intro w h e
    obtain ⟨hw,k⟩ := Finset.mem_sdiff.mp (sub h)
    have out := L.outside _ (L.sub hw)
    rcases Finset.mem_union.mp e with e|e
    · exact (Finset.mem_union.mp e).elim k (fun a=>out (Finset.mem_union_left _ a))
    exact out (Finset.mem_union_right _ (Finset.mem_sdiff.mp e).1)
  intro w hw x hx y hy ex ey
  obtain ⟨hZ,out⟩ := Finset.mem_sdiff.mp (sub hw)
  have split (z : V m) (hz : z∈X∪A∪(B \ D)) (e : c w z=b) :
      z∈X ∨ (z∈A∪B ∧ ¬hits c b X w) := by
    rcases Finset.mem_union.mp hz with h|h
    · rcases Finset.mem_union.mp h with a|a
      · exact .inl a
      exact .inr ⟨Finset.mem_union_left _ a,fun k=>clear _ hw k ⟨_,a,e⟩⟩
    obtain ⟨a,d⟩ := Finset.mem_sdiff.mp h
    refine .inr ⟨Finset.mem_union_right _ a,?_⟩
    rintro ⟨v,hv,k⟩
    have ne : w≠v := fun j=>out (j.symm ▸ hv)
    have eq := L.agree w (L.sub hZ) v (inside hv) ne k z a _ (target _ hv).1 e (target _ hv).2
    exact d (Finset.mem_image.mpr ⟨_,hv,eq.symm⟩)
  rcases split _ hx ex with h|⟨h,k⟩ <;> rcases split _ hy ey with g|⟨g,d⟩
  · exact one _ hw _ h _ g ex ey
  · exact (d ⟨_,h,ex⟩).elim
  · exact (k ⟨_,g,ey⟩).elim
  exact L.simple _ hZ _ h _ g ex ey

theorem supply (L : Layout c b A B W Z) (Q : Returns c b W B) (routes : Routes c b B X)
    (inside : X⊆W) (mark : ∀ x∈X,hits c b B x) (wide : 3*m+1≤X.card+A.card)
    (large : 2*m+4+X.card≤B.card) :
    ∃ K N : Finset (V m),K⊆Z ∧ K⊆N ∧ N⊆W \ X ∧
      Z.card≤(Z∩X).card+K.card+(m+4) ∧
      (∀ w∈W,w∉X→hits c b X w→w∈N) ∧
      (∀ z∈K,∀ w∈N,z≠w→c z w≠b) ∧
      (∀ z∈K,¬hits c b B z) := by
  let N := (W \ X).filter (hits c b X)
  let T := (Z \ X).filter fun z=>sparse c b X z ∧ (hits c b X z→¬hits c b A z)
  let K := (Z \ X) \ T
  have get (z : V m) (hz : z∈K) :
      z∈Z ∧ z∉X ∧ ((hits c b X z ∧ hits c b A z) ∨
      ∃ x∈X,∃ y∈X,x≠y ∧ c z x=b ∧ c z y=b) := by
    obtain ⟨k,no⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨a,d⟩ := Finset.mem_sdiff.mp k
    refine ⟨a,d,?_⟩
    by_cases small : sparse c b X z
    · refine .inl (Classical.byContradiction (fun h=>no (Finset.mem_filter.mpr
        ⟨k,small,fun e f=>h ⟨e,f⟩⟩)))
    unfold sparse at small
    push Not at small
    obtain ⟨x,hx,y,hy,e,f,ne⟩ := small
    exact .inr ⟨x,hx,y,hy,ne,e,f⟩
  have into (w : V m) (h : w∈W) (a : w∉X) (e : hits c b X w) : w∈N :=
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨h,a⟩,e⟩
  have sub : K⊆Z := fun _ h=>(get _ h).1
  refine ⟨K,N,sub,?_,Finset.filter_subset _ _,?_,into,?_,?_⟩
  · intro z hz
    obtain ⟨h,d,e⟩ := get _ hz
    apply into z (L.sub h) d
    rcases e with ⟨e,_⟩|⟨x,hx,y,hy,ne,f,g⟩
    · exact e
    exact ⟨_,hx,f⟩
  · have loss := leave L routes inside mark wide large T (Finset.filter_subset _ _)
      (fun _ h=>(Finset.mem_filter.mp h).2.1) (fun _ h=>(Finset.mem_filter.mp h).2.2)
    have count := Finset.card_inter_add_card_sdiff Z X
    have k : K.card=(Z \ X).card-T.card :=
      Finset.card_sdiff_of_subset (show T⊆Z \ X from Finset.filter_subset _ _)
    omega
  · intro z hz w hw ne e
    obtain ⟨h,d,k⟩ := get _ hz
    obtain ⟨s,y,hy,wy⟩ := Finset.mem_filter.mp hw
    obtain ⟨wW,wX⟩ := Finset.mem_sdiff.mp s
    have zW := L.sub h
    have yw : y≠w := fun j=>wX (j ▸ hy)
    have yz : y≠z := fun j=>d (j ▸ hy)
    rcases k with ⟨_,hit⟩|⟨p,hp,q,hq,diff,f,g⟩
    · exact L.avoid _ (inside hy) (mark _ hy) _ wW _ zW yw yz ne.symm
        ((L.sym _ _).trans wy) hit ((L.sym _ _).trans e)
    obtain ⟨x,hx,xy,zx⟩ : ∃ x∈X,x≠y ∧ c z x=b := by
      by_cases same : p=y
      · exact ⟨_,hq,same ▸ diff.symm,g⟩
      exact ⟨_,hp,same,f⟩
    obtain ⟨t,ht,a,ha,xt,ya,sep⟩ := routes _ hx _ hy xy
    exact sep (Q _ (inside hx) _ zW _ wW _ (inside hy) (fun j=>d (j ▸ hx))
      (fun j=>wX (j ▸ hx)) xy ne yz.symm yw.symm _ ht _ ha xt ya
      ((L.sym _ _).trans zx) e wy)
  intro z hz q
  obtain ⟨h,d,k⟩ := get _ hz
  rcases k with ⟨_,hit⟩|⟨p,hp,r,hr,diff,f,g⟩
  · exact L.only _ (L.sub h) q hit
  obtain ⟨x,hx,ex⟩ := q
  obtain ⟨t,ht,a,ha,pt,ra,sep⟩ := routes _ hp _ hr diff
  have fix (v : V m) (hv : v∈X) (ev : c z v=b) (w : V m) (hw : w∈B) (e : c v w=b) : x=w :=
    L.agree _ (L.sub h) _ (inside hv) (fun j=>d (j.symm ▸ hv)) ev _ hx _ hw ex e
  exact sep ((fix _ hp f _ ht pt).symm.trans (fix _ hr g _ ha ra))

#print axioms supply
end Erdos556External.OddBelow
