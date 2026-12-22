module
import all OddLowerSingle
import all Erdos556External.SelectedDegreeBudget
namespace Erdos556External.OddBelow
open Erdos556 RamseyC9 EdgeDeficitBudget OddSmallSelection OddLower
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {m : Nat} {c : Col m} {b : Fin 3} {A B W Z X Y : Finset (V m)}

theorem hand (G : Graph (8*m+1)) (U : Finset (V m)) :
    (∑ x∈U,G.degreeIn U.toList x)=2*G.edgeCountIn U.toList := by
  have h := G.degree_sum U.toList
  rw [←List.sum_toFinset _ U.nodup_toList,Finset.toList_toFinset] at h
  exact h

theorem sum_le (G : Graph (8*m+1)) (sub : X⊆W) :
    (∑ x∈X,G.degreeIn W.toList x)≤G.edgeCountIn W.toList+Nat.choose X.card 2 := by
  have f := SelectedDegreeBudget.list_rows G W.toList X.toList W.nodup_toList X.nodup_toList
    (fun _ h=>Finset.mem_toList.mpr (sub (Finset.mem_toList.mp h)))
  rw [←List.sum_toFinset _ X.nodup_toList,Finset.toList_toFinset,Finset.length_toList] at f
  exact f

theorem sparse_sum (U T : Finset (V m)) (f : V m→Nat) (sub : T⊆U) (a d : Nat)
    (lt : ∀ x∈T,a≤f x) (rt : ∀ x∈U \ T,d≤f x) :
    T.card*a+(U.card-T.card)*d≤∑ x∈U,f x := by
  have first : T.card*a≤∑ x∈T,f x := by
    simpa only [Finset.sum_const,smul_eq_mul] using
      (Finset.sum_le_sum lt : (∑ _∈T,a)≤∑ x∈T,f x)
  have rest : (U \ T).card*d≤∑ x∈U \ T,f x := by
    simpa only [Finset.sum_const,smul_eq_mul] using
      (Finset.sum_le_sum rt : (∑ _∈U \ T,d)≤∑ x∈U \ T,f x)
  rw [Finset.card_sdiff_of_subset sub] at rest
  have full := Nat.add_le_add first rest
  have sep : Disjoint T (U \ T) := Finset.disjoint_left.mpr (fun _ h k=>(Finset.mem_sdiff.mp k).2 h)
  rw [←Finset.sum_union sep,Finset.union_sdiff_of_subset sub] at full
  exact full

theorem bad_count (M : Graph (8*m+1)) (sub : X⊆W) (size : X.card=13)
    (cost : M.edgeCountIn W.toList≤104) (inner : ∀ x∈X,12≤M.degreeIn W.toList x) :
    (W.filter fun x=>17≤M.degreeIn W.toList x).card≤8 := by
  let f := M.degreeIn W.toList
  let S := W.filter fun x=>17≤f x
  let T := S∩X
  have low : T.card*17+(X.card-T.card)*12≤∑ x∈X,f x :=
    sparse_sum _ _ f Finset.inter_subset_right _ _
      (fun _ h=>(Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2)
      (fun _ h=>inner _ (Finset.mem_sdiff.mp h).1)
  have high := sum_le M sub
  rw [size,show Nat.choose 13 2=78 by decide] at high
  have around := rows M sub (Y:=S \ X)
    (fun _ h=>(Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1)
    (Finset.disjoint_left.mpr fun _ h k=>(Finset.mem_sdiff.mp k).2 h) inner
    (a:=12) (d:=17) (fun _ h=>(Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2)
  have split : T.card+(S \ X).card=S.card := by
    exact Finset.card_inter_add_card_sdiff S X
  change (∑ x∈X,f x)≤M.edgeCountIn W.toList+78 at high
  change S.card≤8
  omega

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

private theorem growOne (L : Layout c b A B W Z) (X T : Finset (V m)) (t : (V m))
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

theorem vacant (L : Layout c b A B W Z) (wide : 3*m≤A.card) (large : 2*m+5≤B.card)
    (v : V m) (hv : v∈W) (no : ¬hits c b A v) :
    Z.card≤(Z.filter fun w=>w≠v ∧ c w v=b ∧ (hits c b A w ∨ hits c b B w)).card+(m+5) := by
  let U := Z.filter fun w=>w≠v ∧ c w v=b ∧ (hits c b A w ∨ hits c b B w)
  change Z.card≤U.card+(m+5)
  by_contra! little
  let T := Z \ insert v U
  have inT (w : V m) (hw : w∈T) : w∈Z ∧ w≠v ∧ w∉U := by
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
  have out (w : V m) (hw : w∈T) (e : hits c b {v} w) : ¬(hits c b A w ∨ hits c b B w) := by
    obtain ⟨h,k,z⟩ := inT w hw
    simp [hits] at e
    exact fun g=>z (Finset.mem_filter.mpr ⟨h,k,e,g⟩)
  refine growOne L {v} T v (by simp;omega) large stock ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [indep]
  · simpa using no
  · exact Finset.singleton_subset_iff.mpr hv
  · exact fun _ h=>(inT _ h).1
  · exact fun w h k=>(inT _ h).2.1 (Finset.mem_singleton.mp k)
  · simp [sparse]
  · exact fun w h e g=>out _ h e (.inl g)
  exact fun w h e y hy k=>(out _ h e (.inr ⟨_,hy,k⟩)).elim

#print axioms vacant
#print axioms bad_count
end Erdos556External.OddBelow
