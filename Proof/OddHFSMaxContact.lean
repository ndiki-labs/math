module
public meta import Lean.PrivateName

import all OddHFSChordSplice
import all C13HamiltonianOutsidePair

/-! Private Erdős #556 collaboration under Christian Hissibini.
The saturated half of the even-order HFS near-spanning branch. -/
namespace Erdos556External.OddHFSMaxContact

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep cycleStep_add cycleStep_period cycleRotation_injective)
open Finset
set_option autoImplicit false

macro "oddHFSOutsidePairFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13HamiltonianOutsidePair name.getId))

noncomputable def contacts {n m : Nat} (G : Graph n) (R : Rim G m) (u : Fin n) : Finset (Fin m) :=
  (oddHFSOutsidePairFact% Erdos556External.C13HamiltonianOutsidePair.touches) G R u

private theorem contacts_iff {n m : Nat} {G : Graph n} {R : Rim G m} {x : Fin n} {i : Fin m} :
    i∈contacts G R x ↔ (relation G).Adj x (R.vertices i) :=
  (oddHFSOutsidePairFact% Erdos556External.C13HamiltonianOutsidePair.contact)

theorem noShort {m : Nat} (i : Fin m) (k : Nat) (pos : 0<k) (fit : k<m) :
    cycleStep i k≠i := by
  intro same
  have stable : cycleStep i 0=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have h : (⟨k,fit⟩:Fin m)=⟨0,by omega⟩ :=
    cycleRotation_injective i (same.trans stable.symm)
  have eq := congrArg Fin.val h
  change k=0 at eq
  omega

theorem of_rim_labels {n m : Nat} (G : Graph n) (R : Rim G m) (size : n=m+2)
    (x y : Fin n) (distinct : x≠y) (xOff : x∉Set.range R.vertices) (yOff : y∉Set.range R.vertices)
    (S : Finset (Fin m)) (sideX : contacts G R x⊆S) (sideY : Disjoint S (contacts G R y))
    (insideOpposite : ∀ i j,(relation G).Adj (R.vertices i) (R.vertices j) →
      ¬(i∈S ↔ j∈S)) : (relation G).Bipartite := by
  classical
  let H := relation G
  have all := (oddHFSOutsidePairFact% Erdos556External.C13HamiltonianOutsidePair.range_plus_two)
    G R size x y distinct xOff yOff
  have classify {u : Fin n} (offX : u≠x) (offY : u≠y) : ∃ i,R.vertices i=u := by
    have listed := all.mem_iff.mp (List.mem_finRange u)
    obtain ⟨i,_,eq⟩ := List.mem_map.mp ((List.mem_append.mp listed).resolve_left (by simp [offX,offY]))
    exact ⟨i,eq⟩
  let colour (u : Fin n) := if x₀ : u=x then false else if y₀ : u=y then true else
    decide (Classical.choose (classify x₀ y₀)∈S)
  have first : colour x=false := by simp [colour]
  have second : colour y=true := by simp [colour,distinct.symm]
  have other (i : Fin m) : colour (R.vertices i)=decide (i∈S) := by
    have neX : R.vertices i≠x := fun h=>xOff ⟨i,h⟩
    have neY : R.vertices i≠y := fun h=>yOff ⟨i,h⟩
    dsimp only [colour]
    rw [dite_eq_right neX,dite_eq_right neY]
    rw [R.vertices.injective (Classical.choose_spec (classify neX neY))]
  refine ⟨colour,?_⟩
  have fromX (t : Fin n) (edge : H.Adj x t) : colour t=true := by
    by_cases eq : t=y
    · exact eq.symm ▸ second
    have different : t≠x := fun h=>H.loopless x (h ▸ edge)
    obtain ⟨i,rfl⟩ := classify different eq
    rw [other]
    exact decide_eq_true (sideX (contacts_iff.mpr edge))
  have fromY (t : Fin n) (edge : H.Adj y t) : colour t=false := by
    by_cases eq : t=x
    · exact eq.symm ▸ first
    have away : t≠y := fun h=>H.loopless y (h ▸ edge)
    obtain ⟨i,rfl⟩ := classify eq away
    rw [other]
    exact decide_eq_false (fun inA=>Finset.disjoint_left.mp sideY inA (contacts_iff.mpr edge))
  intro u v edge equal
  by_cases ux : u=x
  · subst u
    exact Bool.false_ne_true (first.symm.trans (equal.trans (fromX v edge)))
  by_cases uy : u=y
  · subst u
    exact Bool.false_ne_true ((second.symm.trans (equal.trans (fromY v edge))).symm)
  by_cases vx : v=x
  · subst v
    exact Bool.false_ne_true (first.symm.trans (equal.symm.trans (fromX u (H.symmetric edge))))
  by_cases vy : v=y
  · subst v
    exact Bool.false_ne_true ((second.symm.trans (equal.symm.trans (fromY u (H.symmetric edge)))).symm)
  obtain ⟨i,rfl⟩ := classify ux uy
  obtain ⟨j,rfl⟩ := classify vx vy
  rw [other,other] at equal
  exact insideOpposite i j edge (by simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp equal)


theorem bipartite {n m : Nat} (G : Graph n) (R : Rim G m) (size : n=m+2) (room : 6≤m)
    (x y : Fin n) (distinct : x≠y) (xOff : x∉Set.range R.vertices) (yOff : y∉Set.range R.vertices)
    (xy : (relation G).Adj x y) (absent : ¬G.ContainsCycle (m+1))
    (maximal : 2*(contacts G R x).card=m) (nearly : (contacts G R x).card≤(contacts G R y).card+2) :
    (relation G).Bipartite := by
  classical
  let H := relation G
  let A := contacts G R x
  let B := contacts G R y
  let s (i : Fin m) := cycleStep i 1
  let p (i : Fin m) := cycleStep i (m-1)
  have sp (i : Fin m) : s (p i)=i := by
    dsimp only [s,p]
    rw [cycleStep_add,show m-1+1=m by omega,cycleStep_period]
  have ps (i : Fin m) : p (s i)=i := by
    dsimp only [s,p]
    rw [cycleStep_add,show 1+(m-1)=m by omega,cycleStep_period]
  have pp (i : Fin m) : p (p i)=cycleStep i (m-2) := by
    dsimp only [p]
    rw [cycleStep_add,show m-1+(m-1)=(m-2)+m by omega,←cycleStep_add,cycleStep_period]
  have ss (i : Fin m) : s (s i)=cycleStep i 2 := cycleStep_add i 1 1
  have noAdjacent := (oddHFSOutsidePairFact% Erdos556External.C13HamiltonianOutsidePair.noNext)
    G R (by omega) x xOff absent
  have raw := ((oddHFSOutsidePairFact% Erdos556External.C13HamiltonianOutsidePair.shift_count)
    A (show 0<m by omega) noAdjacent).2 maximal
  have toggle (i : Fin m) : i∈A ↔ s i∉A := raw i
  have nextFlip (i : Fin m) : s i∈A ↔ i∉A := by
    have h := toggle i
    tauto
  have prevFlip (i : Fin m) : p i∈A ↔ i∉A := by simpa only [sp] using toggle (p i)
  have afterTwo (i : Fin m) : cycleStep i 2∈A ↔ i∈A := by
    rw [←ss,nextFlip,nextFlip,not_not]
  have beforeTwo (i : Fin m) : cycleStep i (m-2)∈A ↔ i∈A := by
    rw [←pp,prevFlip,prevFlip,not_not]
  have aB : Disjoint A B := Finset.disjoint_left.mpr (by
    intro i hi hb
    have bad := (oddHFSOutsidePairFact% Erdos556External.C13HamiltonianOutsidePair.noTwo)
      G R (by omega) y x distinct.symm yOff xOff (H.symmetric xy) absent
    exact bad i hb ((afterTwo i).mpr hi))
  let U := Aᶜ\B
  have holes : U.card≤2 := by
    have cover : B⊆Aᶜ := fun i hi=>mem_compl.mpr (fun hiA=>Finset.disjoint_left.mp aB hiA hi)
    have h := card_sdiff_add_card_eq_card cover
    rw [card_compl,Fintype.card_fin] at h
    change U.card+B.card=m-A.card at h
    change 2*A.card=m at maximal
    change A.card≤B.card+2 at nearly
    omega
  have p_inj : Function.Injective p := fun i j eq=>(sp i).symm.trans ((congrArg s eq).trans (sp j))
  have s_inj : Function.Injective s := fun i j eq=>(ps i).symm.trans ((congrArg p eq).trans (ps j))
  have neigh (i : Fin m) : p i≠s i := by
    intro eq
    have h : i=s (s i) := (sp i).symm.trans (congrArg s eq)
    exact noShort i 2 (by omega) (by omega) ((ss i).symm.trans h.symm)
  have four (i j : Fin m) (iNe : i≠j)
      (pi : p i∈U) (si : s i∈U) (pj : p j∈U) (sj : s j∈U) : False := by
    have triple (z : Fin m) (hz : z∈U) (zp : z≠p i) (zs : z≠s i) : False := by
      have incl : ({z,p i,s i} : Finset (Fin m))⊆U := by
        simp [insert_subset_iff,hz,pi,si]
      have many := card_le_card incl
      rw [card_insert_of_notMem (by simp [zp,zs]),card_pair (neigh i)] at many
      omega
    by_cases cross : p j=s i
    · have uncross : s j≠p i := by
        intro opposite
        have j2 : j=s (s i) := (sp j).symm.trans (congrArg s cross)
        have i2 : i=s (s j) := (sp i).symm.trans (congrArg s opposite.symm)
        have h : s (s (s (s i)))=i := ((congrArg (fun t=>s (s t)) j2).symm).trans i2.symm
        change cycleStep (cycleStep (cycleStep (cycleStep i 1) 1) 1) 1=i at h
        simp only [cycleStep_add] at h
        exact noShort i 4 (by omega) (by omega) h
      exact triple (s j) sj uncross (fun eq=>iNe (s_inj eq).symm)
    exact triple (p j) pj (fun eq=>iNe (p_inj eq).symm) cross
  have insideOpposite (i j : Fin m) (e : H.Adj (R.vertices i) (R.vertices j)) :
      ¬(i∈A ↔ j∈A) := by
    intro same
    have ne : i≠j := fun eq=>H.loopless (R.vertices i) (eq.symm ▸ e)
    by_cases iA : i∈A
    · have jA := same.mp iA
      have noNext (i j : Fin m) (hi : i∈A) (hj : j∈A) : s i≠j :=
        fun h=>(toggle i).mp hi (h.symm ▸ hj)
      have noP (u v : Fin m) (uA : u∈A) (vA : v∈A)
          (e : H.Adj (R.vertices u) (R.vertices v)) : p v∉B := by
        intro yes
        exact absent (OddHFSChordSplice.predecessor G R (by omega) u v
          (fun eq=>H.loopless (R.vertices u) (eq.symm ▸ e))
          (noNext v u vA uA) e x y xOff yOff xy
          (contacts_iff.mp ((beforeTwo u).mpr uA)) (contacts_iff.mp yes))
      have noS (u v : Fin m) (uA : u∈A) (vA : v∈A)
          (e : H.Adj (R.vertices u) (R.vertices v)) : s v∉B := by
        intro yes
        exact absent (OddHFSChordSplice.successor G R (by omega) u v
          (fun eq=>H.loopless (R.vertices u) (eq.symm ▸ e))
          (noNext u v uA vA) e x y xOff yOff xy
          (contacts_iff.mp ((afterTwo u).mpr uA)) (contacts_iff.mp yes))
      have ppHole (v : Fin m) (vA : v∈A) (miss : p v∉B) : p v∈U :=
        mem_sdiff.mpr ⟨mem_compl.mpr (fun h=>(prevFlip v).mp h vA),miss⟩
      have ssHole (v : Fin m) (vA : v∈A) (miss : s v∉B) : s v∈U :=
        mem_sdiff.mpr ⟨mem_compl.mpr (fun h=>(nextFlip v).mp h vA),miss⟩
      exact four i j ne
        (ppHole i iA (noP j i jA iA (H.symmetric e)))
        (ssHole i iA (noS j i jA iA (H.symmetric e)))
        (ppHole j jA (noP i j iA jA e))
        (ssHole j jA (noS i j iA jA e))
    have jA : j∉A := fun h=>iA (same.mpr h)
    exact absent (C13HamiltonianRimChord.closes G R (by omega) i j ne e x xOff
      (contacts_iff.mp ((prevFlip i).mpr iA)) (contacts_iff.mp ((prevFlip j).mpr jA)))
  exact of_rim_labels G R size x y distinct xOff yOff A (Finset.Subset.refl _) aB insideOpposite

#print axioms bipartite
end Erdos556External.OddHFSMaxContact
