module
import all OddLowerRows
namespace Erdos556External.OddLower
open Erdos556 RamseyC9 EdgeDeficitBudget OddSmallSelection
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {m : Nat} {c : Col m} {b : Fin 3} {A B W Z : Finset (V m)}
private theorem contradiction (L : Layout c b A B W Z)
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

private theorem grow (L : Layout c b A B W Z) (X T : Finset (V m)) (t : (V m))
    (wide : 3*m+1≤X.card+A.card) (large : 2*m+5≤B.card) (stock : m+5≤T.card)
    (xx : indep c b X) (xa : ∀ x∈X,¬hits c b A x)
    (sub : X⊆W) (keep : T⊆Z) (away : ∀ w∈T,w∉X)
    (uniq : ∀ w∈T,sparse c b X w)
    (clear : ∀ w∈T,hits c b X w→¬hits c b A w)
    (single : ∀ w∈T,hits c b X w→∀ y∈B,c w y=b→y=t) : False := by
  have disj : Disjoint X A := Finset.disjoint_left.mpr fun x hx ha=>
    L.outside x (sub hx) (Finset.mem_union_left _ ha)
  refine contradiction L (X∪A) (B.erase t) T ?_ ?_ stock ?_ ?_ ?_ ?_ ?_
  · rw [Finset.card_union_of_disjoint disj];exact wide
  · have small := Finset.card_le_card (show B⊆insert t (B.erase t) by
      intro x hx
      by_cases eq : x=t
      · exact Finset.mem_insert.mpr (.inl eq)
      exact Finset.mem_insert.mpr (.inr (Finset.mem_erase.mpr ⟨eq,hx⟩)))
    have bound := Finset.card_insert_le t (B.erase t)
    omega
  · intro x hx y hy diff edge
    rcases Finset.mem_union.mp hx with a|a <;> rcases Finset.mem_union.mp hy with d|d
    · exact xx _ a _ d diff edge
    · exact xa x a ⟨y,d,edge⟩
    · exact xa y d ⟨x,a,(L.sym y x).trans edge⟩
    exact L.left _ a _ d diff edge
  · exact fun x hx y hy=>L.right _ (Finset.mem_of_mem_erase hx) _ (Finset.mem_of_mem_erase hy)
  · intro x hx hb
    rcases Finset.mem_union.mp hx with a|a
    · exact L.outside x (sub a) (Finset.mem_union_right _ (Finset.mem_of_mem_erase hb))
    exact L.apart _ a (Finset.mem_of_mem_erase hb)
  · intro w hw hv
    have outside := L.outside w (L.sub (keep hw))
    rcases Finset.mem_union.mp hv with h|h
    · exact (Finset.mem_union.mp h).elim (away _ hw) (fun ha=>outside (Finset.mem_union_left _ ha))
    exact outside (Finset.mem_union_right _ (Finset.mem_of_mem_erase h))
  intro w hw x hx y hy ex ey
  have here (z : (V m)) (hz : z∈X∪A∪B.erase t) (edge : c w z=b) :
      z∈X ∨ (z∈A∪B ∧ ¬hits c b X w) := by
    rcases Finset.mem_union.mp hz with h|h
    · rcases Finset.mem_union.mp h with hX|hA
      · exact .inl hX
      exact .inr ⟨Finset.mem_union_left _ hA, fun ev=>clear _ hw ev ⟨z,hA,edge⟩⟩
    obtain ⟨diff,inB⟩ := Finset.mem_erase.mp h
    exact .inr ⟨Finset.mem_union_right _ inB,fun ev=>diff (single _ hw ev z inB edge)⟩
  rcases here x hx ex with e|⟨a,d⟩ <;> rcases here y hy ey with g|⟨f,h⟩
  · exact uniq w hw _ e _ g ex ey
  · exact (h ⟨_,e,ex⟩).elim
  · exact (d ⟨_,g,ey⟩).elim
  exact L.simple _ (keep hw) _ a _ f ex ey

theorem force_adj (L : Layout c b A B W Z) (wide : 3*m≤A.card) (large : 2*m+5≤B.card)
    (v : (V m)) (hv : v∈W) (touch : hits c b B v) :
    ∃ U : Finset (V m),U⊆Z ∧ Z.card≤U.card+(m+5) ∧ indep c b U ∧ ∀ x∈U,hits c b A x ∧ c x v=b := by
  classical
  let U := Z.filter fun w=>w≠v ∧ c w v=b ∧ hits c b A w
  have get (w : (V m)) (hw : w∈U) : w∈Z ∧ w≠v ∧ c w v=b ∧ hits c b A w :=
    Finset.mem_filter.mp hw
  refine ⟨U,Finset.filter_subset _ _,?_,?_,fun w h=>⟨(get w h).2.2.2,(get w h).2.2.1⟩⟩
  · by_contra! little
    let T := Z \ insert v U
    have inT (w : (V m)) (hw : w∈T) : w∈Z ∧ w≠v ∧ w∉U := by
      simpa only [T,Finset.mem_sdiff,Finset.mem_insert,not_or] using hw
    have stock : m+5≤T.card := by
      have a := Finset.card_le_card (show Z⊆T∪insert v U by
        intro x hx
        by_cases h : x∈insert v U
        · exact Finset.mem_union_right _ h
        exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,h⟩))
      have r := Finset.card_union_le T (insert v U)
      have d := Finset.card_insert_le v U
      omega
    have left := L.only v hv touch
    obtain ⟨t,ht,edge⟩ := touch
    refine grow L {v} T t (by simp;omega) large stock ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [indep]
    · simpa using left
    · exact Finset.singleton_subset_iff.mpr hv
    · exact fun w hw=>(inT w hw).1
    · exact fun w hw hit=>(inT w hw).2.1 (Finset.mem_singleton.mp hit)
    · simp [sparse]
    · intro w hw ew hit
      obtain ⟨hZ,ne,out⟩ := inT w hw
      simp [hits] at ew
      exact out (Finset.mem_filter.mpr ⟨hZ,ne,ew,hit⟩)
    intro w hw ew y hy e
    simp [hits] at ew
    exact L.agree w (L.sub (inT w hw).1) v hv (inT w hw).2.1 ew y hy t ht e edge
  intro w hw u hu diff
  obtain ⟨wz,d,e,_⟩ := get w hw
  obtain ⟨uz,f,_,hit⟩ := get u hu
  exact L.avoid v hv touch w (L.sub wz) u (L.sub uz) d.symm f.symm diff ((L.sym v w).trans e) hit


theorem common (L : Layout c b A B W Z) (wide : 3*m-1≤A.card) (large : 2*m+5≤B.card)
    (none : ∀ w∈W,¬hits c b A w) (u : (V m)) (hu : u∈W) (rare : u∉Z)
    (double : ∀ y : (V m),∃ t∈B,c u t=b ∧ t≠y) :
    (Z.filter fun w=>hits c b B w).Nonempty →
    ∃ v∈Z, hits c b B v ∧ ∃ K : Finset (V m), K⊆Z ∧ Z.card≤K.card+(m+5) ∧
      ∀ w∈K,w≠v ∧ c w u=b ∧ c w v=b := by
  classical
  let H := Z.filter fun w=>hits c b B w
  have mLow := L.enough
  have hH (w : (V m)) (h : w∈H) : w∈Z ∧ hits c b B w := Finset.mem_filter.mp h
  have miss (w : (V m)) (h : w∈H) : c w u≠b := by
    intro edge
    obtain ⟨hw,y,hy,e⟩ := hH w h
    obtain ⟨t,ht,f,diff⟩ := double y
    have different : w≠u := fun eq=>rare (eq ▸ hw)
    exact diff (L.agree _ hu _ (L.sub hw) different.symm ((L.sym u w).trans edge) _ ht _ hy f e)
  rintro ⟨v,hv⟩
  change v∈H at hv
  obtain ⟨hZ,t,ht,edge⟩ := hH v hv
  have hvW := L.sub hZ
  have uv : u≠v := fun eq=>rare (eq.symm ▸ hZ)
  let K := Z.filter fun w=>w≠v ∧ c w u=b ∧ c w v=b
  refine ⟨v,hZ,⟨t,ht,edge⟩,K,Finset.filter_subset _ _,?_,fun _ h=>(Finset.mem_filter.mp h).2⟩
  by_contra! little
  let T := Z \ insert v K
  have inT (w : (V m)) (hw : w∈T) : w∈Z ∧ w≠v ∧ w∉K := by
    simpa only [T,Finset.mem_sdiff,Finset.mem_insert,not_or] using hw
  have stock : m+5≤T.card := by
    have a := Finset.card_le_card (show Z⊆T∪insert v K by
      intro x hx
      by_cases h : x∈insert v K
      · exact Finset.mem_union_right _ h
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,h⟩))
    have r := Finset.card_union_le T (insert v K)
    have d := Finset.card_insert_le v K
    omega
  have hit (w : V m) (hw : w∈T) (e : hits c b {u,v} w) : c w u=b ∨ c w v=b := by
    simpa [hits] using e
  have off (w : V m) (hw : w∈T) (e : c w u=b) : ¬hits c b B w :=
    fun k=>miss _ (Finset.mem_filter.mpr ⟨(inT w hw).1,k⟩) e
  refine grow L {u,v} T t ?_ large stock ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [uv];omega
  · intro x hx y hy ne
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact (ne rfl).elim
    · exact fun e=>miss _ hv ((L.sym _ _).trans e)
    · exact miss _ hv
    exact (ne rfl).elim
  · intro x hx
    apply L.only
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      exact hx.elim (fun eq=>eq.symm ▸ hu) (fun eq=>eq.symm ▸ hvW)
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with eq|eq
    · rw [eq]
      obtain ⟨s,hs,e,_⟩ := double t
      exact ⟨s,hs,e⟩
    rw [eq]; exact ⟨t,ht,edge⟩
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    exact hx.elim (fun eq=>eq.symm ▸ hu) (fun eq=>eq.symm ▸ hvW)
  · exact fun w hw=>(inT w hw).1
  · intro w hw member
    obtain ⟨a,d,_⟩ := inT w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    exact member.elim (fun eq=>rare (eq ▸ a)) d
  · intro w hw x hx y hy ex ey
    obtain ⟨a,d,no⟩ := inT w hw
    have forbid : c w u=b→c w v=b→False :=
      fun e f=>no (Finset.mem_filter.mpr ⟨a,d,e,f⟩)
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with eq|eq <;> rcases hy with fq|fq
    · exact eq.trans fq.symm
    · exact (forbid (eq ▸ ex) (fq ▸ ey)).elim
    · exact (forbid (fq ▸ ey) (eq ▸ ex)).elim
    exact eq.trans fq.symm
  · exact fun w hw _=>none w (L.sub (inT w hw).1)
  intro w hw e y hy f
  rcases hit w hw e with k|k
  · exact (off _ hw k ⟨_,hy,f⟩).elim
  exact L.agree w (L.sub (inT w hw).1) v hvW (inT w hw).2.1 k y hy t ht f edge

#print axioms common
#print axioms force_adj
end Erdos556External.OddLower
