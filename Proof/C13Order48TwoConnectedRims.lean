module
public meta import Lean.PrivateName
import all C13Order48ShortSplice
import all C13TwoPentagonTerminalClosure
import all C13Order47AttachmentSums

/-! Christian Hissibini, private. Close the order-48 pentagon pair when
all terminal vertices have the prescribed returns. -/
namespace Erdos556External.C13Order48TwoConnectedRims

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation)
open C13RimCutContacts (count)
open C13Order48ShortSplice (SameSix Across)
set_option autoImplicit false
set_option maxRecDepth 16384

macro "sameBridge48%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13TwoPentagonTerminalClosure name.getId))

theorem aBridge {n : Nat} (G : Graph n) (P Q : Rim G 5) (positive : 0<count P Q) :
    ∃ u v,(relation G).Adj (P.vertices u) (Q.vertices v) := by
  by_contra! none
  have empty (u : Fin 5) : touches Q (P.vertices u)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v h
    exact none u v ((relation G).symmetric ((touches_iff Q _ _).mp h))
  have zero : count P Q=0 := by unfold count;simp [empty]
  omega

theorem avoid_cut {n : Nat} (G : Graph n) (two : (relation G).IsTwoConnected)
    (S : Set (Fin n)) (w : Fin n)
    {x y : Fin n} (hx : x∈S) (hy : y∉S) (nx : x≠w) (ny : y≠w)
    (cover : ∀ a b,a∈S→b∉S→(relation G).Adj a b→a=w ∨ b=w) : False := by
  obtain ⟨a,b,inside,outside,one,other,edge⟩ :=
    C13CutAfterDeletion.crosses (relation G) two S (x:=x) (y:=y) (removed:=w) hx hy nx ny
  exact (cover a b inside outside edge).elim one other

private theorem point_away {n k : Nat} (L : Fin k ↪ Fin n) (room : 2≤k) (w : Fin n) :
    ∃ x∈Set.range L,x≠w := by
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,by omega⟩
  by_cases eq : L a=w
  · have different : L b≠w := by
      intro other
      have h := congrArg Fin.val (L.injective (eq.trans other.symm))
      exact (by decide : ¬(0:Nat)=1) h
    exact ⟨L b,⟨b,rfl⟩,different⟩
  exact ⟨L a,⟨a,rfl⟩,eq⟩

theorem limited {n m : Nat} (G : Graph n) (P : Rim G 5) (F : Fin m ↪ Fin n)
    (clean : Disjoint (Set.range P.vertices) (Set.range F)) (avoid : ¬G.ContainsCycle 13)
    (routes : ∀ {x y},x≠y→C13TerminalPentagonAnchors.ReturnOptions (relation (G.induced F F.injective)) x y) :
    ∃ w,∀ a x,(relation G).Adj (P.vertices a) (F x)→P.vertices a=w ∨ F x=w := by
  classical
  by_cases active : ∃ a x,(relation G).Adj (P.vertices a) (F x)
  · obtain ⟨a,x,first⟩ := active
    by_cases other : ∃ b y,x≠y ∧ (relation G).Adj (P.vertices b) (F y)
    · obtain ⟨b,y,ne,second⟩ := other
      have only := C13TerminalPentagonAnchors.unique_anchor G P F clean avoid routes ne first second
      exact ⟨P.vertices a,fun i j h=>Or.inl (congrArg P.vertices (only i j h))⟩
    exact ⟨F x,fun i j h=>Or.inr (congrArg F (by
      by_contra different
      exact other ⟨i,j,Ne.symm different,h⟩))⟩
  exact ⟨P.vertices 0,fun a x h=>False.elim (active ⟨a,x,h⟩)⟩

theorem exit_past {n m : Nat} (G : Graph n) (P Q : Rim G 5) (F : Fin m ↪ Fin n)
    (two : (relation G).IsTwoConnected)
    (cover : ∀ z,z∈Set.range P.vertices ∨ z∈Set.range Q.vertices ∨ z∈Set.range F)
    (pc : Disjoint (Set.range P.vertices) (Set.range F)) (room : 2≤m)
    (a : Fin 5)
    (only : ∀ u v,(relation G).Adj (P.vertices u) (Q.vertices v)→u=a) :
    ∃ b x,b≠a ∧ (relation G).Adj (P.vertices b) (F x) := by
  obtain ⟨left,inside,away⟩ := point_away P.vertices (by decide) (P.vertices a)
  obtain ⟨right,inRoom,rightAway⟩ := point_away F room (P.vertices a)
  have out : right∉Set.range P.vertices := fun h=>Set.disjoint_left.mp pc h inRoom
  obtain ⟨u,v,uP,vOut,uNew,_,edge⟩ :=
    C13CutAfterDeletion.crosses (relation G) two (Set.range P.vertices)
      (removed:=P.vertices a) inside out away rightAway
  obtain ⟨b,rfl⟩ := uP
  have ne : b≠a := fun eq=>uNew (congrArg P.vertices eq)
  rcases cover v with vP|⟨i,rfl⟩|⟨x,rfl⟩
  · exact False.elim (vOut vP)
  · exact False.elim (ne (only b i edge))
  exact ⟨b,x,ne,edge⟩

theorem without_deletion {n m : Nat} (G : Graph n) (P Q : Rim G 5) (F : Fin m ↪ Fin n)
    (two : (relation G).IsTwoConnected)
    (cover : ∀ z,z∈Set.range P.vertices ∨ z∈Set.range Q.vertices ∨ z∈Set.range F)
    (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices))
    (pc : Disjoint (Set.range P.vertices) (Set.range F)) (qc : Disjoint (Set.range Q.vertices) (Set.range F))
    (room : 2≤m) (avoid : ¬G.ContainsCycle 13)
    (shortRoutes : ∀ {x y},x≠y→C13TerminalPentagonAnchors.ReturnOptions (relation (G.induced F F.injective)) x y)
    (long : ∀ {x y},x≠y→SameSix (relation (G.induced F F.injective)) x y ∨ Across (relation (G.induced F F.injective)) x y) :
    False := by
  classical
  let S := Set.range P.vertices∪Set.range Q.vertices
  have flipped (z : Fin n) : z∈Set.range Q.vertices ∨ z∈Set.range P.vertices ∨ z∈Set.range F := by
    rcases cover z with hp|hq|hf
    · exact Or.inr (Or.inl hp)
    · exact Or.inl hq
    exact Or.inr (Or.inr hf)
  have noUnion (w : Fin n)
      (pOnly : ∀ a x,(relation G).Adj (P.vertices a) (F x)→P.vertices a=w ∨ F x=w)
      (qOnly : ∀ a x,(relation G).Adj (Q.vertices a) (F x)→Q.vertices a=w ∨ F x=w) : False := by
    obtain ⟨u,uIn,uNew⟩ := point_away P.vertices (by decide) w
    obtain ⟨v,vIn,vNew⟩ := point_away F room w
    have free : v∉S := by
      rintro (p|q)
      · exact Set.disjoint_left.mp pc p vIn
      exact Set.disjoint_left.mp qc q vIn
    apply avoid_cut G two S w (Or.inl uIn) free uNew vNew
    intro a b left right edge
    obtain ⟨x,rfl⟩ : b∈Set.range F := by
      rcases cover b with p|q|f
      · exact False.elim (right (Or.inl p))
      · exact False.elim (right (Or.inr q))
      exact f
    rcases left with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact pOnly i x edge
    exact qOnly i x edge
  by_cases zero : count P Q=0
  · obtain ⟨w,pOnly⟩ := limited G P F pc avoid @shortRoutes
    obtain ⟨u,uIn,uNew⟩ := point_away P.vertices (by decide) w
    obtain ⟨v,vIn,vNew⟩ := point_away F room w
    have free : v∉Set.range P.vertices := fun h=>Set.disjoint_left.mp pc h vIn
    apply avoid_cut G two (Set.range P.vertices) w uIn free uNew vNew
    intro a b left right edge
    obtain ⟨i,rfl⟩ := left
    rcases cover b with p|⟨j,rfl⟩|⟨x,rfl⟩
    · exact False.elim (right p)
    · have hj : j∈touches Q (P.vertices i) := (touches_iff Q _ _).mpr ((relation G).symmetric edge)
      have hcard := Finset.card_pos.mpr (⟨j,hj⟩ : (touches Q (P.vertices i)).Nonempty)
      have part := Finset.single_le_sum (s:=Finset.univ)
        (f:=fun i=> (touches Q (P.vertices i)).card) (fun k _=>Nat.zero_le _) (Finset.mem_univ i)
      change _≤count P Q at part
      omega
    exact pOnly i x edge
  obtain ⟨u,v,edge⟩ := aBridge G P Q (Nat.pos_of_ne_zero zero)
  by_cases one : count P Q≤1
  · have leP (a b : Fin 5) (link : (relation G).Adj (P.vertices a) (Q.vertices b)) : a=u :=
      ((sameBridge48% Erdos556External.C13TwoPentagonTerminalClosure.unique_cut) G P Q one link edge).1
    have leQ (a b : Fin 5) (link : (relation G).Adj (Q.vertices a) (P.vertices b)) : a=v :=
      ((sameBridge48% Erdos556External.C13TwoPentagonTerminalClosure.unique_cut) G P Q one
        ((relation G).symmetric link) edge).2
    obtain ⟨a,x,newP,ax⟩ := exit_past G P Q F two cover pc room u leP
    obtain ⟨b,y,newQ,by'⟩ := exit_past G Q P F two flipped qc room v leQ
    have finish {a b : Fin 5} {x y : Fin m} (hx : (relation G).Adj (P.vertices a) (F x))
        (hy : (relation G).Adj (Q.vertices b) (F y)) (fresh : a≠u ∨ b≠v) (ne : x≠y) : False :=
      avoid (C13Order48ShortSplice.bridge G P Q F apart pc qc hx hy edge
        ((long ne).imp id (fun opp=>⟨fresh,opp⟩)))
    by_cases same : x=y
    · subst y
      apply noUnion (F x)
      · intro i z link
        by_contra! no
        have different : z≠x := fun h=>no.2 (congrArg F h)
        exact finish link by' (Or.inr newQ) different
      intro i z link
      by_contra! no
      have different : x≠z := fun h=>no.2 (congrArg F h.symm)
      exact finish ax link (Or.inl newP) different
    exact finish ax by' (Or.inl newP) same
  have strong : 2≤count P Q := by omega
  have forbid {x y : Fin m} {a b : Fin 5} (ax : (relation G).Adj (P.vertices a) (F x))
      (by' : (relation G).Adj (Q.vertices b) (F y)) (ne : x≠y) : False := by
    rcases long ne with same|across
    · exact avoid (C13Order48ShortSplice.bridge G P Q F apart pc qc ax by' edge (Or.inl same))
    have only {i j : Fin 5} (cut : (relation G).Adj (P.vertices i) (Q.vertices j)) : i=a ∧ j=b := by
      by_contra bad
      have new : a≠i ∨ b≠j := by
        by_contra! equals
        exact bad ⟨equals.1.symm,equals.2.symm⟩
      exact avoid (C13Order48ShortSplice.bridge G P Q F apart pc qc ax by' cut (Or.inr ⟨new,across⟩))
    have cutRow (i : Fin 5) :
        (touches Q (P.vertices i)).card≤ if i=a then 1 else 0 := by
      by_cases same : i=a
      · have sub : touches Q (P.vertices i)⊆{b} := by
          intro j hj
          exact Finset.mem_singleton.mpr (only ((relation G).symmetric ((touches_iff Q _ _).mp hj))).2
        simpa [same] using Finset.card_le_card sub
      have empty : touches Q (P.vertices i)=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        exact same (only ((relation G).symmetric ((touches_iff Q _ _).mp hj))).1
      simp [same,empty]
    have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>cutRow i)
    change count P Q≤_ at total
    have index : (Finset.univ : Finset (Fin 5)).filter (fun i=>i=a)={a} := by ext i;simp
    rw [←Finset.sum_filter,index,Finset.sum_singleton] at total
    omega
  by_cases hasP : ∃ a x,(relation G).Adj (P.vertices a) (F x)
  · obtain ⟨a,x,ax⟩ := hasP
    by_cases hasQ : ∃ b y,(relation G).Adj (Q.vertices b) (F y)
    · obtain ⟨b,y,by'⟩ := hasQ
      have same : x=y := by by_contra diff;exact forbid ax by' diff
      subst y
      apply noUnion (F x)
      · intro i z link
        exact Or.inr (congrArg F (by by_contra ne;exact forbid link by' ne))
      intro i z link
      exact Or.inr (congrArg F (by by_contra ne;exact forbid ax link (Ne.symm ne)))
    obtain ⟨w,only⟩ := limited G P F pc avoid @shortRoutes
    exact noUnion w only (fun i z link=>False.elim (hasQ ⟨i,z,link⟩))
  obtain ⟨w,only⟩ := limited G Q F qc avoid @shortRoutes
  exact noUnion w (fun i z link=>False.elim (hasP ⟨i,z,link⟩)) only

#print axioms limited
#print axioms exit_past
#print axioms without_deletion
end Erdos556External.C13Order48TwoConnectedRims

