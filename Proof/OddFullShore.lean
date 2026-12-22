module
import all OddBelowSupply
namespace Erdos556External.OddFullShore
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

theorem leave (L : Layout c b A B W Z) (inde : indep c b X)
    (inside : X⊆W) (mark : ∀ x∈X,hits c b B x) (wide : 3*m+1≤X.card+A.card)
    (large : 2*m+4+X.card≤B.card)
    (T : Finset (V m)) (sub : T⊆Z \ X)
    (one : ∀ z∈T,sparse c b X z) (clear : ∀ z∈T,hits c b X z→¬hits c b A z) :
    T.card<m+5 := by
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


theorem two_lit (sym : ∀ x y,c x y=c y x) (L : Layout c b A B W Z)
    (wide : 3*m-1≤A.card) (large : 2*m+6≤B.card)
    (none : ∀ w∈W,¬hits c b A w)
    (x y : V m) (hx : x∈W) (hy : y∈W)
    (marked : hits c b B x) (seen : hits c b B y)
    (ne : x≠y) (off : c x y≠b) :
    Z.card≤(colourGraph c sym b).degreeIn W.toList x+(m+6) := by
  let G := colourGraph c sym b
  let D := W.filter (G.Adj x)
  let T := (Z \ {x,y}) \ D
  have out (w : V m) (h : w∈T) : w∈Z ∧ w≠x ∧ w≠y ∧ w∉D := by
    simp only [T,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,not_or] at h
    exact ⟨h.1.1,h.1.2.1,h.1.2.2,h.2⟩
  have ind : indep c b {x,y} := by
    intro u hu v hv d e
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact d rfl
    · exact off e
    · exact off ((sym _ _).trans e)
    exact d rfl
  have into : ({x,y} : Finset (V m))⊆W :=
    Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
  have tags : ∀ z∈({x,y} : Finset (V m)),hits c b B z := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact marked
    exact seen
  have one (w : V m) (h : w∈T) : sparse c b {x,y} w := by
    have miss : c w x≠b := fun e=>(out w h).2.2.2
      (Finset.mem_filter.mpr ⟨L.sub (out w h).1,(out w h).2.1.symm,(sym _ _).trans e⟩)
    have only (u : V m) (k : u∈({x,y} : Finset (V m))) (e : c w u=b) : u=y :=
      Finset.mem_singleton.mp ((Finset.mem_insert.mp k).resolve_left (fun a=>miss (a ▸ e)))
    exact fun _ u _ v e f=>(only _ u e).trans (only _ v f).symm
  have cost := leave L ind into tags (by simp [ne];omega) (by simp [ne];omega)
    T Finset.sdiff_subset one (fun _ h _=>none _ (L.sub (out _ h).1))
  have split := Finset.card_inter_add_card_sdiff (Z \ {x,y}) D
  have raw := Finset.card_inter_add_card_sdiff Z ({x,y} : Finset (V m))
  have k : (Z∩{x,y}).card≤2 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (by simp [ne])
  have j : ((Z \ {x,y})∩D).card≤D.card := Finset.card_le_card Finset.inter_subset_right
  rw [degree_card]
  change Z.card≤D.card+(m+6)
  unfold T at cost
  omega

theorem degrees (sym : ∀ x y,c x y=c y x) (L : Layout c b A B W Z) (R : Layout c b B A W Z)
    (wide : 3*m≤A.card) (large : 3*m-1≤B.card) (stock : 2*m+2≤Z.card)
    (none : ∀ w∈W,¬hits c b B w) :
    ∀ x∈W,m-4≤(colourGraph c sym b).degreeIn W.toList x := by
  let G := colourGraph c sym b
  have low := L.enough
  let X := W.filter (hits c b A)
  have vacancy (u : V m) (inW : u∈W) (absent : ¬hits c b A u) :
      m-3≤G.degreeIn W.toList u ∧ m-3≤X.card := by
    let T := Z.filter fun x=>x≠u ∧ c x u=b ∧ (hits c b A x ∨ hits c b B x)
    have fact : Z.card≤T.card+(m+5) := OddBelow.vacant L wide (by omega) _ inW absent
    have sub : T⊆X := by
      intro x hx
      obtain ⟨h,_,_,hit⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨L.sub h,hit.resolve_right (none _ (L.sub h))⟩
    have inX := Finset.card_le_card sub
    have high : T.card≤G.degreeIn W.toList u := by
      refine row G _ (sub.trans (Finset.filter_subset _ _)) ?_
      intro x hx
      obtain ⟨_,ne,e,_⟩ := Finset.mem_filter.mp hx
      exact ⟨ne.symm,(sym _ _).trans e⟩
    omega
  have many : m-3≤X.card := by
    by_cases all : ∀ x∈W,hits c b A x
    · have e : X=W := Finset.filter_true_of_mem all
      rw [e]
      have sub := Finset.card_le_card L.sub
      omega
    push Not at all
    obtain ⟨x,hx,no⟩ := all
    exact (vacancy _ hx no).2
  intro x hx
  change m-4≤G.degreeIn W.toList x
  by_cases mark : hits c b A x
  swap
  · have := (vacancy _ hx mark).1
    omega
  by_cases any : ∃ y∈X,x≠y ∧ c x y≠b
  · obtain ⟨y,hy,ne,off⟩ := any
    obtain ⟨inY,seen⟩ := Finset.mem_filter.mp hy
    have bound : Z.card≤G.degreeIn W.toList x+(m+6) :=
      two_lit sym R large (by omega) none _ _ hx inY mark seen ne off
    omega
  have sub : X.erase x⊆W := (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
  have count : (X.erase x).card≤G.degreeIn W.toList x := by
    refine row G _ sub ?_
    intro y hy
    obtain ⟨ne,lit⟩ := Finset.mem_erase.mp hy
    exact ⟨ne.symm,Classical.byContradiction (fun k=>any ⟨y,lit,ne.symm,k⟩)⟩
  rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hx,mark⟩ : x∈X)] at count
  change X.card-1≤G.degreeIn W.toList x at count
  omega

#print axioms degrees
end Erdos556External.OddFullShore
