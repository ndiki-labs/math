module
import all OddSmallWitnessFrame
namespace Erdos556External.OddSmallSelection
open Erdos556
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000

abbrev V (m : Nat) := Fin (8*m+1)
abbrev Col (m : Nat) := EdgeColouring (8*m+1)
variable {m : Nat}

def hits (c : (Col m)) (b : Fin 3) (W : Finset (V m)) (v : (V m)) := ∃ x∈W,c v x=b
def indep (c : (Col m)) (b : Fin 3) (W : Finset (V m)) := ∀ x∈W,∀ y∈W,x≠y→c x y≠b
def sparse (c : (Col m)) (b : Fin 3) (W : Finset (V m)) (v : (V m)) :=
  ∀ x∈W,∀ y∈W,c v x=b→c v y=b→x=y

structure Layout (c : (Col m)) (b : Fin 3) (A B W Z : Finset (V m)) : Prop where
  enough : 12≤m
  sym : ∀ x y,c x y=c y x
  free : ¬MonochromaticCycle (2*m+1) c
  left : indep c b A
  right : indep c b B
  apart : ∀ x∈A,x∉B
  outside : ∀ w∈W,w∉A∪B
  sub : Z⊆W
  simple : ∀ w∈Z,sparse c b (A∪B) w
  only : ∀ w∈W,hits c b B w→¬hits c b A w
  agree : ∀ v∈W,∀ w∈W,v≠w→c v w=b→∀ x∈B,∀ y∈B,c v x=b→c w y=b→x=y
  avoid : ∀ v∈W,hits c b B v→∀ w∈W,∀ u∈W,v≠w→v≠u→w≠u→
    c v w=b→hits c b A u→c w u≠b

variable {c : (Col m)} {b : Fin 3} {A B W Z : Finset (V m)}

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

private theorem grow (L : Layout c b A B W Z) (X T : Finset (V m)) (v t : (V m))
    (wide : 3*m+1≤X.card+A.card) (large : 2*m+5≤B.card) (stock : m+5≤T.card)
    (xx : indep c b X) (xa : ∀ x∈X,¬hits c b A x)
    (sub : X⊆W) (keep : T⊆Z) (away : ∀ w∈T,w∉X)
    (uniq : ∀ w∈T,∀ x∈X,c w x=b→x=v)
    (clear : ∀ w∈T,c w v=b→¬hits c b A w)
    (single : ∀ w∈T,c w v=b→∀ y∈B,c w y=b→y=t) : False := by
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
      z=v ∨ (z∈A∪B ∧ c w v≠b) := by
    rcases Finset.mem_union.mp hz with h|h
    · rcases Finset.mem_union.mp h with hX|hA
      · exact .inl (uniq w hw z hX edge)
      exact .inr ⟨Finset.mem_union_left _ hA, fun ev=>clear _ hw ev ⟨z,hA,edge⟩⟩
    obtain ⟨diff,inB⟩ := Finset.mem_erase.mp h
    exact .inr ⟨Finset.mem_union_right _ inB,fun ev=>diff (single _ hw ev z inB edge)⟩
  rcases here x hx ex with e|⟨a,d⟩ <;> rcases here y hy ey with g|⟨f,h⟩
  · exact e.trans g.symm
  · exact (h (e ▸ ex)).elim
  · exact (d (g ▸ ey)).elim
  exact L.simple _ (keep hw) _ a _ f ex ey

theorem force (L : Layout c b A B W Z) (wide : 3*m≤A.card) (large : 2*m+5≤B.card)
    (v : (V m)) (hv : v∈W) (touch : hits c b B v) :
    ∃ U : Finset (V m),U⊆Z ∧ Z.card≤U.card+(m+5) ∧ indep c b U ∧ ∀ x∈U,hits c b A x := by
  classical
  let U := Z.filter fun w=>w≠v ∧ c w v=b ∧ hits c b A w
  have get (w : (V m)) (hw : w∈U) : w∈Z ∧ w≠v ∧ c w v=b ∧ hits c b A w :=
    Finset.mem_filter.mp hw
  refine ⟨U,Finset.filter_subset _ _,?_,?_,fun w h=>(get w h).2.2.2⟩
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
    refine grow L {v} T v t (by simp;omega) large stock ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [indep]
    · simpa using left
    · exact Finset.singleton_subset_iff.mpr hv
    · exact fun w hw=>(inT w hw).1
    · exact fun w hw hit=>(inT w hw).2.1 (Finset.mem_singleton.mp hit)
    · exact fun _ _ _ hx _=>Finset.mem_singleton.mp hx
    · intro w hw ew hit
      obtain ⟨hZ,ne,out⟩ := inT w hw
      exact out (Finset.mem_filter.mpr ⟨hZ,ne,ew,hit⟩)
    intro w hw ew y hy e
    exact L.agree w (L.sub (inT w hw).1) v hv (inT w hw).2.1 ew y hy t ht e edge
  intro w hw u hu diff
  obtain ⟨wz,d,e,_⟩ := get w hw
  obtain ⟨uz,f,_,hit⟩ := get u hu
  exact L.avoid v hv touch w (L.sub wz) u (L.sub uz) d.symm f.symm diff ((L.sym v w).trans e) hit


theorem recruit (L : Layout c b A B W Z) (wide : 3*m≤A.card) (large : 2*m+5≤B.card)
    (many : m+6≤Z.card) (empty : ∀ w∈Z,¬hits c b A w) (none : ∀ w∈Z,¬hits c b B w) : False := by
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<Z.card by omega)
  have stock : m+5≤(Z.erase v).card := by rw [Finset.card_erase_of_mem hv];omega
  refine grow L {v} (Z.erase v) v v (by simp;omega) large stock ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [indep]
  · simpa using empty v hv
  · exact Finset.singleton_subset_iff.mpr (L.sub hv)
  · exact Finset.erase_subset _ _
  · exact fun w hw hit=>(Finset.mem_erase.mp hw).1 (Finset.mem_singleton.mp hit)
  · exact fun _ _ _ hx _=>Finset.mem_singleton.mp hx
  · exact fun w hw _=>empty _ (Finset.mem_of_mem_erase hw)
  exact fun w hw _ y hy e=>(none w (Finset.mem_of_mem_erase hw) ⟨y,hy,e⟩).elim

theorem two (L : Layout c b A B W Z) (wide : 3*m-1≤A.card) (large : 2*m+5≤B.card)
    (u : (V m)) (hu : u∈W) (rare : u∉Z)
    (double : ∀ y : (V m),∃ t∈B,c u t=b ∧ t≠y) :
    (Z.filter fun w=>hits c b B w).card≤m+5 := by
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
  by_contra! many
  change m+5<H.card at many
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<H.card by omega)
  obtain ⟨hZ,t,ht,edge⟩ := hH v hv
  have hvW := L.sub hZ
  have uv : u≠v := fun eq=>rare (eq.symm ▸ hZ)
  have stock : m+5≤(H.erase v).card := by rw [Finset.card_erase_of_mem hv];omega
  refine grow L {u,v} (H.erase v) v t ?_ large stock ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  · exact fun w hw=>(hH w (Finset.mem_of_mem_erase hw)).1
  · intro w hw hit
    obtain ⟨d,inH⟩ := Finset.mem_erase.mp hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hit
    exact hit.elim (fun eq=>rare (eq ▸ (hH _ inH).1)) d
  · intro w hw x hx e
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    exact hx.elim (fun eq=>(miss _ (Finset.mem_of_mem_erase hw) (eq ▸ e)).elim) id
  · intro w hw _
    obtain ⟨h,k⟩ := hH w (Finset.mem_of_mem_erase hw)
    exact L.only w (L.sub h) k
  intro w hw e y hy f
  obtain ⟨d,h⟩ := Finset.mem_erase.mp hw
  exact L.agree w (L.sub (hH w h).1) v hvW d e y hy t ht f edge

#print axioms force
#print axioms recruit
#print axioms two
end Erdos556External.OddSmallSelection
