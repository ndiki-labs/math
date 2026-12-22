module
import all C13RimRuns

/-! Christian Hissibini, private. Four universal vertices would leave an
eight-vertex 2-regular graph. A rim edge in those eight vertices forces
an isolated triangle. At most one such triangle is possible. -/
namespace Erdos556External.C13RimFourExcluded

open SimpleGraph C13RimClosureStructure C13RimRuns
open scoped Classical
set_option autoImplicit false

structure TriangleComponent (G : SimpleGraph (Fin 12)) (A : Finset (Fin 12)) where
  vertices : Finset (Fin 12)
  size : vertices.card=3
  outside : ∀ z∈vertices,z∉A
  clique : ∀ u∈vertices,∀ v∈vertices,u≠v → G.Adj u v
  isolated : ∀ u∈vertices,∀ v,v∉vertices → v∉A → ¬G.Adj u v

private theorem degree_inside (G : SimpleGraph (Fin 12)) (minimum : ∀ v,6≤G.degree v)
    (closed : ∀ x y,x≠y → ¬G.Adj x y → G.degree x+G.degree y≤12)
    (four : (upper G).card=4) (v : Fin 12) (low : v∉upper G) :
    (G.neighborFinset v \ upper G).card=2 := by
  classical
  have included : upper G⊆G.neighborFinset v := by
    intro w high
    exact (G.mem_neighborFinset v w).mpr
      (upper_universal G minimum closed w high v (fun eq=>low (eq ▸ high))).symm
  rw [Finset.card_sdiff_of_subset included,G.card_neighborFinset_eq_degree,lower_degree G minimum v low,four]

private theorem triangle_of (G : SimpleGraph (Fin 12)) (minimum : ∀ v,6≤G.degree v)
    (closed : ∀ x y,x≠y → ¬G.Adj x y → G.degree x+G.degree y≤12)
    (four : (upper G).card=4) {u v : Fin 12} (uu : u∉upper G) (vv : v∉upper G)
    (edge : G.Adj u v) (twins : hood G u=hood G v) :
    ∃ T : TriangleComponent G (upper G),u∈T.vertices ∧ v∈T.vertices := by
  classical
  let A := upper G
  let R := G.neighborFinset u \ A
  let T := insert u R
  have rSize : R.card=2 := degree_inside G minimum closed four u uu
  have uFree : u∉R := by simp [R]
  have tSize : T.card=3 := by rw [Finset.card_insert_of_notMem uFree,rSize]
  have vInside : v∈R := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u v).mpr edge,vv⟩
  have outside (w : Fin 12) (mem : w∈T) : w∉A := by
    rcases Finset.mem_insert.mp mem with rfl|other
    · exact uu
    exact (Finset.mem_sdiff.mp other).2
  have inside (w : Fin 12) (mem : w∈T) : w∈hood G u := by
    rcases Finset.mem_insert.mp mem with rfl|other
    · exact Finset.mem_insert_self _ _
    exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mp other).1
  have clique (a : Fin 12) (inA : a∈T) (b : Fin 12) (inB : b∈T) (ne : a≠b) : G.Adj a b := by
    rcases Finset.mem_insert.mp inA with sameA|otherA
    · subst a
      rcases Finset.mem_insert.mp inB with sameB|otherB
      · exact (ne sameB.symm).elim
      exact (G.mem_neighborFinset u b).mp (Finset.mem_sdiff.mp otherB).1
    rcases Finset.mem_insert.mp inB with sameB|otherB
    · subst b
      exact ((G.mem_neighborFinset u a).mp (Finset.mem_sdiff.mp otherA).1).symm
    have shared : a=v ∨ b=v := by
      by_contra! neither
      have count : (R.erase v).card≤1 := by rw [Finset.card_erase_of_mem vInside,rSize]
      exact ne (Finset.card_le_one.mp count a (Finset.mem_erase.mpr ⟨neither.1,otherA⟩)
        b (Finset.mem_erase.mpr ⟨neither.2,otherB⟩))
    rcases shared with atA|atB
    · subst a
      have stored := inside b inB
      rw [twins] at stored
      exact (G.mem_neighborFinset v b).mp ((Finset.mem_insert.mp stored).resolve_left ne.symm)
    subst b
    have stored := inside a inA
    rw [twins] at stored
    exact ((G.mem_neighborFinset v a).mp ((Finset.mem_insert.mp stored).resolve_left ne)).symm
  have isolated (w : Fin 12) (member : w∈T) (z : Fin 12) (out : z∉T) (low : z∉A) : ¬G.Adj w z := by
    intro contact
    have filled : insert z (T.erase w)⊆G.neighborFinset w \ A := by
      intro x hx
      rcases Finset.mem_insert.mp hx with same|more
      · subst x
        exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset w z).mpr contact,low⟩
      have data := Finset.mem_erase.mp more
      exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset w x).mpr (clique w member x data.2 data.1.symm),
        outside x data.2⟩
    have count := Finset.card_le_card filled
    rw [Finset.card_insert_of_notMem (fun h=>out (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem member,tSize,degree_inside G minimum closed four w (outside w member)] at count
    omega
  exact ⟨⟨T,tSize,outside,clique,isolated⟩,Finset.mem_insert_self _ _,Finset.mem_insert_of_mem vInside⟩

private theorem triangles_coincide (G : SimpleGraph (Fin 12)) (minimum : ∀ v,6≤G.degree v)
    (closed : ∀ x y,x≠y → ¬G.Adj x y → G.degree x+G.degree y≤12)
    (four : (upper G).card=4) (P Q : TriangleComponent G (upper G)) : P.vertices=Q.vertices := by
  classical
  by_cases meet : ∃ w∈P.vertices,w∈Q.vertices
  · obtain ⟨w,wp,wq⟩ := meet
    apply Finset.eq_of_subset_of_card_le _ (by rw [P.size,Q.size])
    intro z zp
    by_cases same : w=z
    · exact same ▸ wq
    by_contra zq
    exact Q.isolated w wq z zq (P.outside z zp) (P.clique w wp z zp same)
  let A := upper G
  let B := (Finset.univ : Finset (Fin 12)) \ A
  let S := B \ (P.vertices ∪ Q.vertices)
  have apart : Disjoint P.vertices Q.vertices :=
    Finset.disjoint_left.mpr (by intro w member other;exact meet ⟨w,member,other⟩)
  have included : P.vertices ∪ Q.vertices⊆B := by
    intro u member
    apply Finset.mem_sdiff.mpr
    exact ⟨Finset.mem_univ _,(Finset.mem_union.mp member).elim (P.outside u) (Q.outside u)⟩
  have bSize : B.card=8 := by
    unfold B A
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,four]
  have sSize : S.card=2 := by
    unfold S
    rw [Finset.card_sdiff_of_subset included,Finset.card_union_of_disjoint apart,P.size,Q.size,bSize]
  obtain ⟨u,member⟩ := Finset.card_pos.mp (by omega : 0<S.card)
  have own := Finset.mem_sdiff.mp member
  have free := (Finset.mem_sdiff.mp own.1).2
  have all : G.neighborFinset u \ A⊆S.erase u := by
    intro v near
    have data := Finset.mem_sdiff.mp near
    have edge := (G.mem_neighborFinset u v).mp data.1
    refine Finset.mem_erase.mpr ⟨edge.ne.symm,Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,data.2⟩,?_⟩⟩
    intro hit
    rcases Finset.mem_union.mp hit with vp|vq
    · exact P.isolated v vp u (fun h=>own.2 (Finset.mem_union_left _ h)) free edge.symm
    exact Q.isolated v vq u (fun h=>own.2 (Finset.mem_union_right _ h)) free edge.symm
  have limit := Finset.card_le_card all
  rw [Finset.card_erase_of_mem member,sSize,degree_inside G minimum closed four u free] at limit
  omega

theorem upper_not_four (G : SimpleGraph (Fin 12)) (minimum : ∀ v,6≤G.degree v)
    (closed : ∀ x y,x≠y → ¬G.Adj x y → G.degree x+G.degree y≤12)
    (rim : ∀ i : Fin 12,G.Adj i (i+1))
    (triangles : ∀ i : Fin 12,5≤({w : Fin 12 | G.Adj i w ∧ G.Adj (i+1) w} : Set (Fin 12)).ncard) :
    (upper G).card≠4 := by
  classical
  intro four
  let A := upper G
  let marked := A ∪ A.image (fun i=>i-1)
  let S := (Finset.univ : Finset (Fin 12)) \ marked
  have enough : 4≤S.card := by
    have touched := Finset.card_union_le A (A.image (fun i=>i-1))
    have image := Finset.card_image_le (f := fun i : Fin 12=>i-1) (s:=A)
    change A.card=4 at four
    change marked.card≤A.card+(A.image (fun i=>i-1)).card at touched
    unfold S
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  have ends (i : Fin 12) (member : i∈S) : i∉A ∧ i+1∉A := by
    have absent := (Finset.mem_sdiff.mp member).2
    exact ⟨fun hit=>absent (Finset.mem_union_left _ hit),
      fun hit=>absent (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i+1,hit,by simp⟩))⟩
  have triangle (i : Fin 12) (member : i∈S) :
      ∃ T : TriangleComponent G A,i∈T.vertices ∧ i+1∈T.vertices := by
    obtain ⟨lo,hi⟩ := ends i member
    have twin := closed_neighbours_match G (rim i) (lower_degree G minimum i lo)
      (lower_degree G minimum (i+1) hi) (triangles i)
    exact triangle_of G minimum closed four lo hi (rim i) twin
  obtain ⟨first,entry⟩ := Finset.card_pos.mp (by omega : 0<S.card)
  obtain ⟨T,_,_⟩ := triangle first entry
  have contained (i : Fin 12) (member : i∈S) : i∈T.vertices ∧ i+1∈T.vertices := by
    obtain ⟨Q,hit,next⟩ := triangle i member
    rw [←triangles_coincide G minimum closed four Q T]
    exact ⟨hit,next⟩
  let pack (i : ↥S) : ↥((⊤ : SimpleGraph ↥T.vertices).edgeFinset) :=
    ⟨s(⟨i.val,(contained i.val i.property).1⟩,⟨i.val+1,(contained i.val i.property).2⟩),
      SimpleGraph.mem_edgeFinset.mpr (fun eq=>(rim i.val).ne (congrArg Subtype.val eq))⟩
  have once : Function.Injective pack := by
    intro u v eq
    have pair := Sym2.eq_iff.mp (congrArg Subtype.val eq)
    rcases pair with ⟨same,_⟩|⟨first,second⟩
    · exact Subtype.ext (congrArg (fun w : ↥T.vertices=>w.val) same)
    have two : u.val+1+1=u.val := by
      have a : u.val=v.val+1 := congrArg Subtype.val first
      have b : u.val+1=v.val := congrArg Subtype.val second
      rw [b,←a]
    exact ((show ∀ k : Fin 12,k+1+1≠k by decide) _ two).elim
  have cap := Fintype.card_le_of_injective pack once
  rw [Fintype.card_coe,Fintype.card_coe,SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_coe,T.size] at cap
  have contra : Nat.choose 3 2 < 4 := by decide
  omega

#print axioms upper_not_four
end Erdos556External.C13RimFourExcluded
