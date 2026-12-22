module
public meta import Lean.PrivateName
import all OddGeneralDeletionMargin

/-! The shortest odd cycle of order seven excludes both triangles and
pentagons. Its deleted vertices therefore contain at most two neighbours
of any vertex retained in the induced graph. -/
namespace Erdos556External.OddSevenCycleLossTwo

open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents
open TwoPathExtension (degree)
open scoped Classical
set_option autoImplicit false

macro "sevenNoTriangle%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `OddGeneralDeletionMargin
    `Erdos556External.OddGeneralDeletionMargin.no_triangle))
macro "sevenDeletedOrder%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `OddGeneralDeletionMargin
    `Erdos556External.OddGeneralDeletionMargin.deleted_count))

private theorem no_both_along_three {V : Type} {G : SimpleGraph V} (T : OddBase G 3)
    {x a b c d : V} (distinct : [a,b,c,d].Nodup)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (xa : G.Adj x a) : ¬G.Adj x d := by
  intro xd
  have xneB : x≠b := by
    intro same
    subst x
    exact sevenNoTriangle% G T (by decide) c b d bc.symm cd xd
  have xneC : x≠c := by
    intro same
    subst x
    exact sevenNoTriangle% G T (by decide) b a c ab.symm bc xa.symm
  have nd : [x,a,b,c,d].Nodup :=
    List.nodup_cons.mpr ⟨by simp [xa.ne,xneB,xneC,xd.ne],distinct⟩
  let R : Path G.Adj 5 := Erdos556.IndexedPaths.ofList [x,a,b,c,d]
    ⟨nd,.cons xa (.cons ab (.cons bc (.cons cd (.single _))))⟩ rfl
  have impossible := T.shortest 2 (by decide) R xd.symm
  omega

private theorem misses_end {V : Type} {G : SimpleGraph V} (T : OddBase G 3) (x : V)
    (i j : Fin 7) (edge : G.Adj (T.path.vertex i) (T.path.vertex j)) :
    ∃ k : Fin 7,(k=i ∨ k=j) ∧ ¬G.Adj x (T.path.vertex k) := by
  by_cases incident : G.Adj x (T.path.vertex i)
  · exact ⟨j,Or.inr rfl,fun next=>sevenNoTriangle% G T (by decide) x _ _ incident next edge⟩
  exact ⟨i,Or.inl rfl,incident⟩

private theorem degree_after_deletion_excluding {V : Type} [Fintype V]
    (G : SimpleGraph V) (D E : Set V) (x : ↥(Dᶜ))
    (inside : E⊆D) (missing : ∀ y∈E,¬G.Adj x.val y) :
    degree G.Adj x.val≤degree (G.induce Dᶜ).Adj x+(D.ncard-E.ncard) := by
  classical
  let old := {y : V // G.Adj x.val y}
  let remaining := {y : ↥(Dᶜ) // (G.induce Dᶜ).Adj x y}
  let removed := D \ E
  let send : old → Sum remaining removed := fun y =>
    if h : y.val∈D then .inr ⟨y.val,h,fun inE=>missing y.val inE y.property⟩
    else .inl ⟨⟨y.val,h⟩,y.property⟩
  let physical : Sum remaining removed → V := Sum.elim (fun y=>y.val.val) Subtype.val
  have agree (y : old) : physical (send y)=y.val := by
    dsimp only [send]
    split_ifs <;> rfl
  have injective : Function.Injective send := by
    intro u v same
    exact Subtype.ext ((agree u).symm.trans ((congrArg physical same).trans (agree v)))
  have counted := Fintype.card_le_of_injective send injective
  rw [Fintype.card_sum] at counted
  have size : Fintype.card removed=D.ncard-E.ncard := by
    rw [Set.fintypeCard_eq_ncard]
    exact Set.ncard_sdiff inside
  rw [size] at counted
  exact counted

private theorem three_absences {V : Type} {G : SimpleGraph V} (T : OddBase G 3) (x : V) :
    ∃ i j k : Fin 7, i≠j ∧ i≠k ∧ j≠k ∧
      T.path.vertex i∈T.deleted ∧ T.path.vertex j∈T.deleted ∧ T.path.vertex k∈T.deleted ∧
      ¬G.Adj x (T.path.vertex i) ∧ ¬G.Adj x (T.path.vertex j) ∧ ¬G.Adj x (T.path.vertex k) := by
  let v := T.path.vertex
  have d1 : v 1∈T.deleted := ⟨1,by decide,rfl⟩
  have d2 : v 2∈T.deleted := ⟨2,by decide,rfl⟩
  have d4 : v 4∈T.deleted := ⟨4,by decide,rfl⟩
  have d5 : v 5∈T.deleted := ⟨5,by decide,rfl⟩
  have d6 : v 6∈T.deleted := ⟨6,by decide,rfl⟩
  obtain ⟨i,side,missI⟩ := misses_end T x 1 2 (T.path.step 1)
  have di : v i∈T.deleted := side.elim (fun h=>h.symm ▸ d1) (fun h=>h.symm ▸ d2)
  have distinct (j : Fin 7) (high : 4≤j.val) : i≠j := by
    intro same
    rcases side with rfl|rfl <;> subst j <;> norm_num at high
  by_cases x4 : G.Adj x (v 4)
  · have miss5 : ¬G.Adj x (v 5) := fun edge=>
      sevenNoTriangle% G T (by decide) x _ _ x4 edge (T.path.step 4)
    by_cases x6 : G.Adj x (v 6)
    · have nd14 : [v 1,v 2,v 3,v 4].Nodup := by
        simpa only [List.map_cons,List.map_nil] using
          (show ([1,2,3,4] : List (Fin 7)).Nodup by decide).map T.path.injective
      have nd62 : [v 6,v 0,v 1,v 2].Nodup := by
        simpa only [List.map_cons,List.map_nil] using
          (show ([6,0,1,2] : List (Fin 7)).Nodup by decide).map T.path.injective
      have miss1 : ¬G.Adj x (v 1) := fun x1 =>
        no_both_along_three T nd14 (T.path.step 1) (T.path.step 2) (T.path.step 3) x1 x4
      have miss2 : ¬G.Adj x (v 2) :=
        no_both_along_three T nd62 T.close (T.path.step 0) (T.path.step 1) x6
      exact ⟨1,2,5,by decide,by decide,by decide,d1,d2,d5,miss1,miss2,miss5⟩
    exact ⟨i,5,6,distinct 5 (by decide),distinct 6 (by decide),by decide,di,d5,d6,missI,miss5,x6⟩
  obtain ⟨k,tail,missK⟩ := misses_end T x 5 6 (T.path.step 5)
  have dk : v k∈T.deleted := tail.elim (fun h=>h.symm ▸ d5) (fun h=>h.symm ▸ d6)
  have above : 4≤k.val := by rcases tail with rfl|rfl <;> decide
  have away : (4 : Fin 7)≠k := by rcases tail with rfl|rfl <;> decide
  exact ⟨i,4,k,distinct 4 (by decide),distinct k above,away,di,d4,dk,missI,x4,missK⟩

theorem degree_loss {V : Type} [Fintype V] {G : SimpleGraph V}
    (T : OddBase G 3) (x : ↥(T.deletedᶜ)) :
    degree G.Adj x.val≤degree (G.induce T.deletedᶜ).Adj x+2 := by
  classical
  obtain ⟨i,j,k,ij,ik,jk,di,dj,dk,mi,mj,mk⟩ := three_absences T x.val
  let I : Finset (Fin 7) := {i,j,k}
  let E : Set V := T.path.vertex '' (I : Set (Fin 7))
  have sizeI : I.card=3 := by simp [I,ij,ik,jk]
  have sizeE : E.ncard=3 := by
    unfold E
    rw [Set.ncard_image_of_injective _ T.path.injective,Set.ncard_coe_finset]
    exact sizeI
  have choice {a : Fin 7} (has : a∈(I : Set (Fin 7))) : a=i ∨ a=j ∨ a=k := by
    change a∈I at has
    simpa [I] using has
  have subset : E⊆T.deleted := by
    rintro _ ⟨a,has,rfl⟩
    rcases choice has with rfl|rfl|rfl
    · exact di
    · exact dj
    exact dk
  have missing : ∀ y∈E,¬G.Adj x.val y := by
    rintro _ ⟨a,has,rfl⟩
    rcases choice has with rfl|rfl|rfl
    · exact mi
    · exact mj
    exact mk
  have lost := degree_after_deletion_excluding G T.deleted E x subset missing
  have count : T.deleted.ncard=5 := sevenDeletedOrder% T
  omega

#print axioms degree_loss
end Erdos556External.OddSevenCycleLossTwo
