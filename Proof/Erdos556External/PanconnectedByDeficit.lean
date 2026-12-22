module
public meta import Lean.PrivateName
import all Erdos556External.HamiltonConnectedOre
import all Erdos556External.ActualCoreComponents
import all Erdos556External.SeparatorGeometry
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-! Christian Hissibini, private. A graph on n vertices with at most
n−4 missing edges has paths of all admissible lengths between given
ends. This proves the edge criterion used at the small side of an odd
separator, through actual deletions and the Hamilton degree-sum lemma. -/
namespace Erdos556External.PanconnectedByDeficit

open SimpleGraph Erdos556.OddWindows SeparatorGeometry
open scoped Classical
set_option autoImplicit false
universe u

macro "orePanFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.HamiltonConnectedOre name.getId))

private theorem degree_pair {V : Type u} [Fintype V] (G : SimpleGraph V)
    (budget : Gᶜ.edgeFinset.card+4≤Fintype.card V) {x y : V} (different : x≠y) :
    Fintype.card V+1≤G.degree x+G.degree y := by
  classical
  let H := Gᶜ
  let X := H.incidenceFinset x
  let Y := H.incidenceFinset y
  have unionBound : (X∪Y).card≤H.edgeFinset.card :=
    Finset.card_le_card (Finset.union_subset (H.incidenceFinset_subset x) (H.incidenceFinset_subset y))
  have interBound : (X∩Y).card≤1 := by
    apply Finset.card_le_one.mpr
    intro a aIn b bIn
    have unique {e : Sym2 V} (inBoth : e∈X∩Y) : e=Sym2.mk x y := by
      obtain ⟨left,right⟩ := Finset.mem_inter.mp inBoth
      have onLeft := (SimpleGraph.mem_incidenceFinset.mp left).2
      have onRight := (SimpleGraph.mem_incidenceFinset.mp right).2
      exact (Sym2.mem_and_mem_iff different).mp ⟨onLeft,onRight⟩
    exact (unique aIn).trans (unique bIn).symm
  have identity : (X∪Y).card+(X∩Y).card=H.degree x+H.degree y := by
    rw [Finset.card_union_add_card_inter]
    simp only [X,Y,card_incidenceFinset_eq_degree]
  change H.edgeFinset.card+4≤Fintype.card V at budget
  have gx := G.degree_compl x
  have gy := G.degree_compl y
  have xRoom := G.degree_lt_card_verts x
  have yRoom := G.degree_lt_card_verts y
  change H.degree x=Fintype.card V-1-G.degree x at gx
  change H.degree y=Fintype.card V-1-G.degree y at gy
  omega

private theorem missing_only_at_ends {V : Type u} [Fintype V] (G : SimpleGraph V)
    {x y : V} (different : x≠y) {q : Nat} (long : 2≤q) (room : q<Fintype.card V)
    (structural : ∀ z : V,z≠x → z≠y → ¬0<Gᶜ.degree z) : Nonempty (ComponentPath G q x y) := by
  classical
  let n := Fintype.card V
  obtain ⟨order⟩ := (orePanFact% Erdos556External.HamiltonConnectedOre.complete_order)
    (⊤ : SimpleGraph V) (fun _ _ distinct=>distinct) x y different (by omega)
  let f (i : Fin (q+1)) : Fin n :=
    ⟨if i.val=q then n-1 else i.val,by split <;> have h:=i.isLt <;> omega⟩
  have injective : Function.Injective f := by
    intro i j same
    have equal := congrArg Fin.val same
    have iRoom := i.isLt
    have jRoom := j.isLt
    apply Fin.ext
    dsimp only [f] at equal
    split at equal <;> split at equal <;> omega
  let w := order.vertex ∘ f
  have starts : w ⟨0,by omega⟩=x := by simpa only [w,f,Function.comp_apply,if_neg (by omega : 0≠q)] using order.starts
  have ends : w ⟨q,by omega⟩=y := by simpa only [w,f,Function.comp_apply,if_true] using order.ends
  have once := order.vertex.injective.comp injective
  have inBetween (i : Fin (q+1)) (low : (0 : Nat) < i.val) (high : i.val<q) : w i≠x ∧ w i≠y := by
    constructor
    · intro equal
      have index := congrArg Fin.val (once (equal.trans starts.symm))
      change i.val=0 at index
      omega
    · intro equal
      have index := congrArg Fin.val (once (equal.trans ends.symm))
      change i.val=q at index
      omega
  refine ⟨⟨⟨w,once,?_⟩,starts,ends⟩⟩
  intro i
  let a : Fin (q+1) := ⟨i.val,by have h:=i.isLt;omega⟩
  let b : Fin (q+1) := ⟨i.val+1,by have h:=i.isLt;omega⟩
  change G.Adj (w a) (w b)
  by_contra absent
  have ha := i.isLt
  have distinct : w a≠w b := fun same=>by
    have eq := congrArg Fin.val (once same)
    change i.val=i.val+1 at eq
    omega
  have edge := (G.compl_adj _ _).mpr ⟨distinct,absent⟩
  by_cases first : i.val=0
  · have middle := inBetween b (by dsimp only [b];omega) (by dsimp only [b];omega)
    exact structural (w b) middle.1 middle.2 ((Gᶜ.degree_pos_iff_exists_adj (w b)).mpr ⟨w a,edge.symm⟩)
  have middle := inBetween a (by dsimp only [a];omega) (by dsimp only [a];omega)
  exact structural (w a) middle.1 middle.2 ((Gᶜ.degree_pos_iff_exists_adj (w a)).mpr ⟨w b,edge⟩)

private theorem path_of_two {V : Type u} [Fintype V] (G : SimpleGraph V)
    {x y : V} (different : x≠y) (degree : Fintype.card V+1≤G.degree x+G.degree y) :
    Nonempty (ComponentPath G 2 x y) := by
  classical
  let A := G.neighborFinset x
  let B := G.neighborFinset y
  have cap : (A∪B).card≤Fintype.card V := Finset.card_le_univ _
  have exactCount := Finset.card_union_add_card_inter A B
  change (A∪B).card+(A∩B).card=G.degree x+G.degree y at exactCount
  obtain ⟨w,member⟩ := Finset.card_pos.mp (show 0<(A∩B).card by omega)
  obtain ⟨first,last⟩ := Finset.mem_inter.mp member
  have xw := (G.mem_neighborFinset x w).mp first
  have yw := (G.mem_neighborFinset y w).mp last
  let R : Path G.Adj 3 := Erdos556.IndexedPaths.ofList [x,w,y]
    ⟨by simp [List.nodup_cons,different,xw.ne,yw.ne.symm],
      .cons xw (.cons yw.symm (.single _))⟩ rfl
  exact ⟨⟨R,rfl,rfl⟩⟩

theorem prescribed :
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
      (budget : Gᶜ.edgeFinset.card+4≤Fintype.card V) {x y : V} (different : x≠y)
      {q : Nat},2≤q → q<Fintype.card V → Nonempty (ComponentPath G q x y) := by
  classical
  have descend : ∀ n,∀ {V : Type u} [Fintype V],Fintype.card V=n → ∀ G : SimpleGraph V,
      Gᶜ.edgeFinset.card+4≤n → ∀ {x y : V},x≠y → ∀ {q : Nat},2≤q → q<n →
        Nonempty (ComponentPath G q x y) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro V _ size G budget x y different q long room
      have dense : Gᶜ.edgeFinset.card+4≤Fintype.card V := by rwa [size]
      have pair := degree_pair G dense different
      by_cases two : q=2
      · subst q
        exact path_of_two G different pair
      by_cases whole : q+1=n
      · obtain ⟨order⟩ := HamiltonConnectedOre.prescribed G (by omega) x y different
          (fun a b distinct _=>degree_pair G dense distinct)
        let vertex (i : Fin (q+1)) : V := order.vertex ⟨i.val,by have h:=i.isLt;omega⟩
        refine ⟨⟨⟨vertex,fun _ _ equal=>Fin.ext (congrArg (fun j : Fin (Fintype.card V) => j.val) (order.vertex.injective equal)),?_⟩,?_ ,?_⟩⟩
        · intro i
          exact order.edge i.val (by have h:=i.isLt;omega)
        · exact order.starts
        · have eq : (⟨q,by omega⟩ : Fin (Fintype.card V))=⟨Fintype.card V-1,by omega⟩ :=
            Fin.ext (by change q=Fintype.card V-1;omega)
          exact (congrArg order.vertex eq).trans order.ends
      by_cases canDelete : ∃ z : V,z≠x ∧ z≠y ∧ 0<Gᶜ.degree z
      · obtain ⟨z,zx,zy,incident⟩ := canDelete
        let D : Set V := {z}
        let W := ↥(Dᶜ)
        let H := G.induce Dᶜ
        let x' : W := ⟨x,by simp [D,zx.symm]⟩
        let y' : W := ⟨y,by simp [D,zy.symm]⟩
        have labels : x'≠y' := fun same=>different (congrArg Subtype.val same)
        have order : Fintype.card W+1=n := by
          have count : Nat.card W+1=Nat.card V := by
            simpa only [←Nat.card_eq_fintype_card,D,Set.ncard_singleton] using
              ActualCoreComponents.complement_order D
          simpa only [Nat.card_eq_fintype_card,size] using count
        have complement : Hᶜ=Gᶜ.induce Dᶜ := by
          ext a b
          change (a≠b ∧ ¬G.Adj a.val b.val) ↔ (a.val≠b.val ∧ ¬G.Adj a.val b.val)
          exact and_congr (not_congr Subtype.ext_iff) Iff.rfl
        have fewer : (Gᶜ.induce ({z}:Set V)ᶜ).edgeFinset.card+4≤Fintype.card W := by
          rw [Gᶜ.card_edgeFinset_induce_compl_singleton,Gᶜ.card_edgeFinset_deleteIncidenceSet]
          have cap := Gᶜ.degree_le_card_edgeFinset z
          omega
        have deleted : Hᶜ.edgeFinset.card+4≤Fintype.card W := by
          simpa only [←Set.ncard_coe_finset,coe_edgeFinset,complement,D] using fewer
        obtain ⟨P⟩ := ih (Fintype.card W) (by omega) rfl H
          (by simpa only [←Set.ncard_coe_finset,coe_edgeFinset] using deleted) labels long (by omega)
        let R : Path G.Adj (q+1) :=
          ⟨fun i=>(P.path.vertex i).val,fun _ _ same=>P.path.injective (Subtype.ext same),P.path.step⟩
        exact ⟨⟨R,congrArg Subtype.val P.starts,congrArg Subtype.val P.ends⟩⟩
      have fixed : ∀ z : V,z≠x → z≠y → ¬0<Gᶜ.degree z := fun z zx zy h=>canDelete ⟨z,zx,zy,h⟩
      exact missing_only_at_ends G different long (by omega) fixed
  intro V _ G budget x y different q long room
  exact descend (Fintype.card V) rfl G budget different long room

#print axioms prescribed

end Erdos556External.PanconnectedByDeficit
