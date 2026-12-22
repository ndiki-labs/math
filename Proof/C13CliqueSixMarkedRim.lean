module
public meta import Lean.PrivateName
import all C13CliqueCycleRoutes

/-! Christian Hissibini, private. In the six-clique short-return branch,
a two-connected block with a nine- or ten-cycle has at most two marked
vertices. The disjoint connections use the real block. -/
namespace Erdos556External.C13CliqueSixMarkedRim

open RamseyC12 C12RostaFrame C12ExteriorGeodesic C13PathsOnDisjointSets SimpleGraph
open C12ShortCircumference (relation)
open RamseyC9 (cycleStep)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "cycleRouteFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueCycleRoutes name.getId))
macro "rimDeletionFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13StabilityOnColourBlocks name.getId))

def Free {n : Nat} (G : RamseyC9.Graph n) (mark : Fin n→Prop) : Prop :=
  ∀ k,6≤k → ∀ x y,mark x → mark y → ¬Nonempty (G.SimplePath k x y)

private def separate {k : Nat} (a b : Fin k) : Prop :=
  ∃ l : Fin k,6≤l.val ∧ (cycleStep a l.val=b ∨ cycleStep b l.val=a)

private theorem three9 : ∀ a b c : Fin 9,a≠b→a≠c→b≠c →
    separate a b ∨ separate a c ∨ separate b c := by unfold separate;decide +kernel

private theorem three10 : ∀ a b c : Fin 10,a≠b→a≠c→b≠c →
    separate a b ∨ separate a c ∨ separate b c := by unfold separate;decide +kernel

private theorem four7 : ∀ a b c d : Fin 7,a≠b→a≠c→a≠d→b≠c→b≠d→c≠d →
    separate a b ∨ separate a c ∨ separate a d ∨ separate b c ∨ separate b d ∨ separate c d := by
  unfold separate
  decide +kernel

private theorem four8 : ∀ a b c d : Fin 8,a≠b→a≠c→a≠d→b≠c→b≠d→c≠d →
    separate a b ∨ separate a c ∨ separate a d ∨ separate b c ∨ separate b d ∨ separate c d := by
  unfold separate
  decide +kernel

private theorem separate_forbidden {n k : Nat} (G : Graph n) {mark : Fin n→Prop} (free : Free (relation G) mark)
    (R : Rim G k) {a b : Fin k} (ha : mark (R.vertices a)) (hb : mark (R.vertices b))
    (far : separate a b) : False := by
  obtain ⟨l,wide,orient⟩ := far
  obtain ⟨P⟩ := C13PathsOnDisjointSets.rim G R l.isLt orient
  exact free l.val wide _ _ ha hb ⟨P.path⟩

theorem four_forbidden {n k : Nat} (G : Graph n) {mark : Fin n→Prop} (free : Free (relation G) mark)
    (R : Rim G k) (lo : 7≤k) (hi : k≤10) (t : Fin 4 ↪ Fin k) (hits : ∀ i,mark (R.vertices (t i))) :
    False := by
  have dif {i j : Fin 4} (ne : i≠j) : t i≠t j := fun eq=>ne (t.injective eq)
  have checks : separate (t 0) (t 1) ∨ separate (t 0) (t 2) ∨ separate (t 0) (t 3) ∨
      separate (t 1) (t 2) ∨ separate (t 1) (t 3) ∨ separate (t 2) (t 3) := by
    rcases (show k=7∨k=8∨k=9∨k=10 by omega) with rfl|rfl|rfl|rfl
    · exact four7 _ _ _ _ (dif (by decide)) (dif (by decide)) (dif (by decide))
        (dif (by decide)) (dif (by decide)) (dif (by decide))
    · exact four8 _ _ _ _ (dif (by decide)) (dif (by decide)) (dif (by decide))
        (dif (by decide)) (dif (by decide)) (dif (by decide))
    · rcases three9 (t 0) (t 1) (t 2) (dif (by decide)) (dif (by decide)) (dif (by decide)) with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    rcases three10 (t 0) (t 1) (t 2) (dif (by decide)) (dif (by decide)) (dif (by decide)) with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  rcases checks with h|h|h|h|h|h
  · exact separate_forbidden G free R (hits 0) (hits 1) h
  · exact separate_forbidden G free R (hits 0) (hits 2) h
  · exact separate_forbidden G free R (hits 0) (hits 3) h
  · exact separate_forbidden G free R (hits 1) (hits 2) h
  · exact separate_forbidden G free R (hits 1) (hits 3) h
  exact separate_forbidden G free R (hits 2) (hits 3) h

private theorem off_pair {n k : Nat} (G : Graph n) (R : Rim G k) (lo : 9≤k)
    (two : (relation G).IsTwoConnected) {x y : Fin n} (distinct : x≠y) (fresh : x∉Set.range R.vertices)
    {mark : Fin n→Prop} (mx : mark x) (my : mark y) (free : Free (relation G) mark) : False := by
  classical
  let A := Finset.univ.map R.vertices
  let B : Finset (Fin n) := {x,y}
  let H := physicalGraph G
  have twoA : 2≤A.card := by simp [A];omega
  have twoB : 2≤B.card := by simp [B,distinct]
  have inA (w : Fin n) : w∈A ↔ w∈Set.range R.vertices := by simp [A,Set.mem_range]
  have connected (S : Set (Fin n)) (small : S.ncard<2) : (H.induce Sᶜ).Connected := by
    change ((C13StabilityOnColourBlocks.actual (relation G)).induce Sᶜ).Connected
    exact (rimDeletionFact% Erdos556External.C13StabilityOnColourBlocks.all_small) _ two.1
      ((rimDeletionFact% Erdos556External.C13StabilityOnColourBlocks.deletionConnected) _ two) S small
  obtain ⟨a,b,P,onceA,onceB,info,apart⟩ :=
    Erdos556External.TwoTerminalRoutes.recruit H 2 connected A B twoA twoB
  have isMarked (i : Fin 2) : mark (b i) := by
    have edge := (info i).2.1
    rcases (show b i=x∨b i=y by simpa [B] using edge) with eq|eq
    · exact eq.symm ▸ mx
    exact eq.symm ▸ my
  have some : ∃ i,b i=x := by
    by_contra! none
    have other (i : Fin 2) : b i=y := (show b i=x∨b i=y by simpa [B] using (info i).2.1).resolve_left (none i)
    exact (by decide : (0:Fin 2)≠1) (onceB ((other 0).trans (other 1).symm))
  obtain ⟨which,lands⟩ := some
  have positive : 0<(P which).length := by
    by_contra! no
    have near := (info which).2.2.1.nil_iff_eq.mp (Walk.length_eq_zero_iff.mp (by omega : (P which).length=0))
    exact fresh ((inA _).mp ((near.trans lands) ▸ (info which).1))
  have longSides : 1≤(P 0).length+(P 1).length := by
    fin_cases which
    · change 0<(P 0).length at positive
      omega
    change 0<(P 1).length at positive
    omega
  let support (i : Fin 2) : Set (Fin n) := {w | w∈(P i).support}
  have toRoute (i : Fin 2) : On (relation G) (P i).length (a i) (b i) (support i) := by
    let S := P i
    let vertex (j : Fin (S.length+1)) := S.getVert j.val
    have fits (j : Fin (S.length+1)) : j.val≤S.length := by have := j.isLt;omega
    refine ⟨⟨vertex,?_,S.getVert_zero,S.getVert_length,?_⟩,fun j=>S.getVert_mem_support _⟩
    · intro j t eq
      exact Fin.ext ((info i).2.2.1.getVert_injOn (fits j) (fits t) eq)
    intro j
    exact S.adj_getVert_succ (show j.val<S.length from j.isLt)
  obtain ⟨u,eu⟩ := (inA _).mp (info 0).1
  obtain ⟨v,ev⟩ := (inA _).mp (info 1).1
  have different : u≠v := fun eq=>(by decide : (0:Fin 2)≠1)
    (onceA (eu.symm.trans ((congrArg R.vertices eq).trans ev)))
  obtain ⟨l,lMin,lMax,orient⟩ := (cycleRouteFact% Erdos556External.C13CliqueCycleRoutes.longer_arc)
    (by omega : 3≤k) (by omega : 2*5≤k+1) u v different
  obtain ⟨arc⟩ := C13PathsOnDisjointSets.rim G R lMax orient
  let middle : On (relation G) l (a 0) (a 1) (Set.range R.vertices) :=
    ⟨arc.path.reframe eu ev,arc.contained⟩
  let first : On (relation G) (P 0).length (b 0) (a 0) (support 0) :=
    ⟨(toRoute 0).path.reverse,fun i=>by simpa only [RamseyC9.Graph.SimplePath.reverse] using (toRoute 0).contained i.rev⟩
  have atFirst (w : Fin n) (h : w∈support 0) (onRim : w∈Set.range R.vertices) : w=a 0 :=
    (info 0).2.2.2.1 w h ((inA w).mpr onRim)
  have atLast (w : Fin n) (h : w∈support 0∪Set.range R.vertices) (j : w∈support 1) : w=a 1 := by
    rcases h with h|h
    · exact (apart 0 1 (by decide) w h j).elim
    exact (info 1).2.2.2.1 w j ((inA w).mpr h)
  let begin := (cycleRouteFact% Erdos556External.C13CliqueCycleRoutes.joinAt) first middle atFirst
  let joined := (cycleRouteFact% Erdos556External.C13CliqueCycleRoutes.joinAt) begin (toRoute 1) atLast
  exact free _ (by omega) _ _ (isMarked 0) (isMarked 1) ⟨joined.path⟩

theorem at_most_two {n k : Nat} (G : Graph n) (R : Rim G k) (lo : 9≤k) (hi : k≤10)
    (two : (relation G).IsTwoConnected) (mark : Fin n→Prop) (free : Free (relation G) mark) :
    ((Finset.univ : Finset (Fin n)).filter mark).card≤2 := by
  classical
  let A := (Finset.univ : Finset (Fin n)).filter mark
  by_contra! large
  have plenty : 3≤A.card := by change 2<A.card at large;omega
  obtain ⟨U,sub,size⟩ := Finset.exists_subset_card_eq plenty
  let e := (finCongr size.symm).trans U.equivFin.symm
  let t : Fin 3 ↪ Fin n := ⟨fun i=>(e i).val,fun _ _ eq=>e.injective (Subtype.ext eq)⟩
  have all (i : Fin 3) : mark (t i) := (Finset.mem_filter.mp (sub (e i).property)).2
  have inside (i : Fin 3) : t i∈Set.range R.vertices := by
    by_contra h
    let j : Fin 3 := if i=0 then 1 else 0
    have ne : i≠j := by by_cases eq : i=0 <;> simp [j,eq]
    exact off_pair G R lo two (fun eq=>ne (t.injective eq)) h (all i) (all j) free
  let v (i : Fin 3) := Classical.choose (inside i)
  have keys (i : Fin 3) : R.vertices (v i)=t i := Classical.choose_spec (inside i)
  have dif {i j : Fin 3} (ne : i≠j) : v i≠v j := fun eq=>ne (t.injective ((keys i).symm.trans
    ((congrArg R.vertices eq).trans (keys j))))
  have ready (i : Fin 3) : mark (R.vertices (v i)) := (keys i).symm ▸ all i
  have hits : separate (v 0) (v 1) ∨ separate (v 0) (v 2) ∨ separate (v 1) (v 2) := by
    rcases (show k=9∨k=10 by omega) with rfl|rfl
    · exact three9 _ _ _ (dif (by decide)) (dif (by decide)) (dif (by decide))
    exact three10 _ _ _ (dif (by decide)) (dif (by decide)) (dif (by decide))
  rcases hits with h|h|h
  · exact separate_forbidden G free R (ready 0) (ready 1) h
  · exact separate_forbidden G free R (ready 0) (ready 2) h
  exact separate_forbidden G free R (ready 1) (ready 2) h

#print axioms four_forbidden
#print axioms at_most_two
end Erdos556External.C13CliqueSixMarkedRim
