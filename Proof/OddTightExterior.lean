module
import all OddTightHamilton
import all OddWideShore
namespace Erdos556External.OddTightExterior
open Erdos556 RamseyC9 OddWideShore
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 5000000
variable {m : Nat} {G : Graph (8*m+1)} {A B E : Finset (Fin (8*m+1))} {f : Fin (8*m+1) → Fin (8*m+1)}

private theorem sum_perm {a b : List Nat} (permutation : a.Perm b) : a.sum=b.sum := by
  induction permutation with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons,ih]
  | swap x y rest => simp only [List.sum_cons,Nat.add_left_comm]
  | trans _ _ first second => exact first.trans second

theorem degree (G : Graph (8*m+1)) (U : Finset (Fin (8*m+1))) (x : Fin (8*m+1)) :
    G.degreeIn U.toList x=(U.filter (G.Adj x)).card := by
  have e := U.nodup_toList.card_eq_countP (P:=G.Adj x)
  rw [Finset.toList_toFinset] at e
  exact e.symm

theorem neighbours (F : Frame G A B E f) (x : (V m)) (hx : x∈E)
    (high : m≤G.degreeIn E.toList x) :
    (m+1)≤(E.filter (fun w=>f w=f x)).card := by
  let D := E.filter (G.Adj x)
  have sub : insert x D⊆E.filter (fun w=>f w=f x) := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|k
    · exact Finset.mem_filter.mpr ⟨hx,rfl⟩
    obtain ⟨w,e⟩ := Finset.mem_filter.mp k
    exact Finset.mem_filter.mpr ⟨w,(F.anchored _ hx _ w e).symm⟩
  have n := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem (show x∉D from fun h=>G.loopless _ (Finset.mem_filter.mp h).2)] at n
  rw [degree] at high
  change m≤D.card at high
  omega

theorem outside_anchor (F : Frame G A B E f) (low : A.card=(3*m+1)) (small : B.card=(3*m))
    (v : (V m)) (hv : v∈E) (high : m≤G.degreeIn E.toList v) :
    f v∈A ∧ (∀ x∈E,f x=f v) ∧ (∀ x∈E,m≤G.degreeIn E.toList x) ∧ (m+1)≤G.degreeIn E.toList (f v) := by
  let a := f v
  let Z := E.filter fun w=>f w=a
  have nZ : (m+1)≤Z.card := neighbours F _ hv high
  have inE : Z⊆E := Finset.filter_subset _ _
  have atZ (z : (V m)) (h : z∈Z) : f z=a := (Finset.mem_filter.mp h).2
  have inA : a∈A := by
    by_contra no
    have bad := F.clear A Z F.left (F.off.mono Finset.subset_union_left inE)
      (fun z hz y hy e=>no (((F.touch _ (inE hz) _ (Finset.mem_union_left _ hy) e).trans
        (atZ _ hz)) ▸ hy)) low.ge
    omega
  have ecount : E.card=(2*m) := by have := F.total;omega
  have noB (w : (V m)) (hw : w∈E) : f w∉B := by
    intro seen
    have rare : f w≠a := fun e=>Finset.disjoint_left.mp F.sep inA (e ▸ seen)
    have off : w∉A := fun h=>Finset.disjoint_left.mp F.off (Finset.mem_union_left _ h) hw
    have miss (u : (V m)) (hu : u∈A) : ¬G.Adj w u := fun e=>
      Finset.disjoint_left.mp F.sep hu ((F.touch _ hw _ (Finset.mem_union_left _ hu) e).symm ▸ seen)
    let U := insert w (A.erase a)
    have count : U.card=(3*m+1) := by
      unfold U
      rw [Finset.card_insert_of_notMem (show w∉A.erase a from fun h=>off (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem inA,low];omega
    have independent : Free G U := by
      intro x hx y hy
      rcases Finset.mem_insert.mp hx with h|h <;> rcases Finset.mem_insert.mp hy with k|k
      · rw [h,k];exact G.loopless _
      · rw [h];exact miss _ (Finset.mem_of_mem_erase k)
      · rw [k];exact fun e=>miss _ (Finset.mem_of_mem_erase h) (G.symmetric e)
      exact F.left _ (Finset.mem_of_mem_erase h) _ (Finset.mem_of_mem_erase k)
    have apart : Disjoint U Z := by
      apply Finset.disjoint_left.mpr
      intro x hx xz
      rcases Finset.mem_insert.mp hx with h|h
      · exact rare (atZ _ (h ▸ xz))
      exact Finset.disjoint_left.mp F.off (Finset.mem_union_left _ (Finset.mem_of_mem_erase h)) (inE xz)
    have no (z : (V m)) (hz : z∈Z) (x : (V m)) (hx : x∈U) (e : G.Adj z x) : False := by
      rcases Finset.mem_insert.mp hx with h|h
      · subst x
        exact rare ((F.anchored _ (inE hz) _ hw e).symm.trans (atZ _ hz))
      obtain ⟨ne,k⟩ := Finset.mem_erase.mp h
      exact ne ((F.touch _ (inE hz) _ (Finset.mem_union_left _ k) e).trans (atZ _ hz))
    have bad := F.clear U Z independent apart no count.ge
    omega
  have degreeAll (x : (V m)) (hx : x∈E) : m≤G.degreeIn E.toList x := by
    let Q := E.erase x
    let D := E.filter (G.Adj x)
    let W := Q \ D
    let U := insert x B
    have miss (w : (V m)) (h : w∈E) (u : (V m)) (k : u∈B) : ¬G.Adj w u := fun e=>
      noB _ h ((F.touch _ h _ (Finset.mem_union_right _ k) e) ▸ k)
    have n : U.card=(3*m+1) := by
      unfold U
      rw [Finset.card_insert_of_notMem (show x∉B from fun h=>
        Finset.disjoint_left.mp F.off (Finset.mem_union_right _ h) hx),small]
    have independent : Free G U := by
      intro y hy z hz
      rcases Finset.mem_insert.mp hy with h|h <;> rcases Finset.mem_insert.mp hz with k|k
      · rw [h,k];exact G.loopless _
      · rw [h];exact miss x hx _ k
      · rw [k];exact fun e=>miss x hx _ h (G.symmetric e)
      exact F.right _ h _ k
    have apart : Disjoint U W := by
      apply Finset.disjoint_left.mpr
      intro w u t
      obtain ⟨ne,k⟩ := Finset.mem_erase.mp (Finset.mem_sdiff.mp t).1
      exact Finset.disjoint_left.mp F.off
        (Finset.mem_union_right _ ((Finset.mem_insert.mp u).resolve_left ne)) k
    have none (w : (V m)) (h : w∈W) (y : (V m)) (s : y∈U) (e : G.Adj w y) : False := by
      obtain ⟨q,p⟩ := Finset.mem_sdiff.mp h
      have k := Finset.mem_of_mem_erase q
      rcases Finset.mem_insert.mp s with rfl|t
      · exact p (Finset.mem_filter.mpr ⟨k,G.symmetric e⟩)
      exact miss _ k _ t e
    have lim := F.clear U W independent apart none n.ge
    have into : D⊆Q := by
      intro y hy
      obtain ⟨k,e⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_erase.mpr ⟨fun t=>G.loopless x (t ▸ e),k⟩
    have eq : W.card=Q.card-D.card := Finset.card_sdiff_of_subset into
    have num : Q.card=(2*m-1) := by unfold Q;rw [Finset.card_erase_of_mem hx,ecount]
    rw [degree]
    change m≤D.card
    omega
  have all (x : (V m)) (hx : x∈E) : f x=a := by
    by_contra ne
    let S := E.filter fun w=>f w=f x
    have many : (m+1)≤S.card := neighbours F _ hx (degreeAll x hx)
    have dis : Disjoint S Z := Finset.disjoint_left.mpr (fun _ s z=>
      ne ((Finset.mem_filter.mp s).2.symm.trans (atZ _ z)))
    have count := Finset.card_le_card (Finset.union_subset (show S⊆E from Finset.filter_subset _ _) inE)
    rw [Finset.card_union_of_disjoint dis] at count
    omega
  refine ⟨inA,all,degreeAll,?_⟩
  let D := E.filter (G.Adj a)
  have no (z : (V m)) (hz : z∈E \ D) (u : (V m)) (hu : u∈A) (e : G.Adj z u) : False := by
    obtain ⟨k,n⟩ := Finset.mem_sdiff.mp hz
    have fixed : u=a := (F.touch _ k _ (Finset.mem_union_left _ hu) e).trans (all _ k)
    exact n (Finset.mem_filter.mpr ⟨k,G.symmetric (fixed ▸ e)⟩)
  have d := F.clear A (E \ D) F.left (F.off.mono Finset.subset_union_left Finset.sdiff_subset)
    no low.ge
  rw [Finset.card_sdiff_of_subset (show D⊆E from Finset.filter_subset _ _)] at d
  rw [degree]
  change (m+1)≤D.card
  omega

theorem limit (stock : 10≤m) (F : Frame G A B E f) (low : A.card=(3*m+1)) (small : B.card=(3*m))
    (free : ¬ExteriorBlockReduction.ContainsExact G (2*m+1)) :
    G.edgeCount≤G.edgeCountIn (A∪B).toList+(Nat.choose (2*m+1) 2-Nat.choose (m+1) 2) := by
  have count : E.card=(2*m) := by have := F.total;omega
  by_contra! more
  let L:=(A∪B).toList
  let R:=E.toList
  have part : (L++R).Perm (List.finRange (8*m+1)) := by
    have nd : (L++R).Nodup := List.nodup_append.mpr
      ⟨Finset.nodup_toList _,Finset.nodup_toList _,fun x hx y hy e=>
        Finset.disjoint_left.mp F.off (Finset.mem_toList.mp hx) (e.symm ▸ Finset.mem_toList.mp hy)⟩
    have size : (L++R).length=(List.finRange (8*m+1)).length := by
      simp only [L,R,List.length_append,Finset.length_toList,Finset.card_union_of_disjoint F.sep,
        List.length_finRange];exact F.total
    apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange _)).mpr
    intro x
    refine ⟨fun _=>List.mem_finRange _,?_⟩
    intro _
    by_contra out
    have bigger:=(List.nodup_cons.mpr ⟨out,nd⟩).length_le_of_subset
      (show x::(L++R)⊆List.finRange (8*m+1) from fun _ _=>List.mem_finRange _)
    rw [List.length_cons] at bigger
    omega
  have singular : ∀ x∈R,G.degreeIn L x≤1 := by
    intro x hx
    apply CutEdgeBudget.simple_degree_le_one G L (Finset.nodup_toList _)
    intro a ha b hb left right
    exact (F.touch _ (Finset.mem_toList.mp hx) _ (Finset.mem_toList.mp ha) left).trans
      (F.touch _ (Finset.mem_toList.mp hx) _ (Finset.mem_toList.mp hb) right).symm
  have cross:=CutEdgeBudget.row_sum_le R (G.degreeIn L) 1 singular
  have eq:=G.edgeCountIn_perm part
  rw [Graph.edgeCountIn_finRange,Graph.edgeCountIn_append,CutEdgeBudget.cross_symmetric] at eq
  change G.edgeCountIn L+G.edgeCountIn R+(R.map (G.degreeIn L)).sum=G.edgeCount at eq
  change G.edgeCountIn L+(Nat.choose (2*m+1) 2-Nat.choose (m+1) 2)<G.edgeCount at more
  rw [show R.length=E.card from Finset.length_toList _,Nat.mul_one] at cross
  obtain ⟨v,hv,high⟩ : ∃ v∈E,m≤G.degreeIn R v := by
    by_contra! sparse
    have bound := CutEdgeBudget.row_sum_le R (G.degreeIn R) (m-1)
      (fun x h=>Nat.le_sub_one_of_lt (sparse x (Finset.mem_toList.mp h)))
    rw [G.degree_sum,show R.length=(2*m) from (Finset.length_toList _).trans count] at bound
    have total := InitialHereditaryCore.choose_twice (2*m+1)
    have lowCount := InitialHereditaryCore.choose_twice (m+1)
    rw [show (2*m+1)-1=2*m by omega,show (2*m+1)*(2*m)=4*(m*m)+2*m by ring] at total
    rw [show m+1-1=m by omega,show (m+1)*m=m*m+m by ring] at lowCount
    have sq : (2*m)*(m-1)+2*m=2*(m*m) := by
      calc
        _ = 2*m*(m-1+1) := by ring
        _ = _ := by rw [show m-1+1=m by omega];ring
    omega
  obtain ⟨a,all,many,strong⟩ := outside_anchor F low small v hv high
  have mem : f v∈A∪B := Finset.mem_union_left _ a
  have fresh : f v∉E := fun h=>Finset.disjoint_left.mp F.off mem h
  let D := (A∪B).erase (f v)
  have list : (f v::D.toList).Perm L := by
    have nd : (f v::D.toList).Nodup := List.nodup_cons.mpr ⟨by simp [D],D.nodup_toList⟩
    apply (List.perm_ext_iff_of_nodup nd (Finset.nodup_toList _)).mpr
    intro y
    by_cases same : y=f v
    · simp [same,mem]
    simp [same,D]
  have zero (y : Fin (8*m+1)) (h : y∈D.toList) : G.degreeIn R y=0 := by
    obtain ⟨ne,hy⟩ := Finset.mem_erase.mp (Finset.mem_toList.mp h)
    apply CutEdgeBudget.degree_zero
    intro w hw e
    have wE : w∈E := Finset.mem_toList.mp hw
    exact ne ((F.touch w wE y hy (G.symmetric e)).trans (all _ wE))
  have bound := CutEdgeBudget.row_sum_le D.toList (G.degreeIn R) 0 (fun y h=>(zero y h).le)
  rw [Nat.mul_zero] at bound
  have budget := sum_perm (list.map (G.degreeIn R))
  rw [List.map_cons,List.sum_cons,CutEdgeBudget.cross_symmetric G L R] at budget
  let T := insert (f v) E
  have size : T.card=(2*m+1) := by unfold T;rw [Finset.card_insert_of_notMem fresh,count]
  have actual : (f v::R).Perm T.toList := by
    have nd : (f v::R).Nodup := List.nodup_cons.mpr ⟨by simpa [R] using fresh,E.nodup_toList⟩
    apply (List.perm_ext_iff_of_nodup nd (Finset.nodup_toList _)).mpr
    simp [R,T]
  have dense : (Nat.choose (2*m+1) 2-Nat.choose (m+1) 2)<G.edgeCountIn T.toList := by
    rw [←G.edgeCountIn_perm actual]
    change (Nat.choose (2*m+1) 2-Nat.choose (m+1) 2)<G.degreeIn R (f v)+G.edgeCountIn R
    omega
  refine OddTightHamilton.hamilton (by omega) free T size ?_ dense
  intro x hx
  have mono : G.degreeIn E.toList x≤G.degreeIn T.toList x := by
    rw [degree,degree]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
  rcases Finset.mem_insert.mp hx with h|h
  · rw [h] at mono ⊢
    omega
  exact (many _ h).trans mono

#print axioms outside_anchor
#print axioms limit
end Erdos556External.OddTightExterior
