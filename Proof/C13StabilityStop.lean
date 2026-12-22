module
public meta import Lean.PrivateName
import all C13LabelledRim
import all C13RimInputs
import all C13SplitRim
import all Erdos556External.HamiltonConnectedClosure

/-! Christian Hissibini, private. Discharge the no-contraction stability
stop by closing the longest rim under the Hamilton path criterion. -/
namespace Erdos556External.C13StabilityStop

open SimpleGraph Erdos556.OddWindows C13StabilityRecruitment C13RimGeometry
open C13RimClosureStructure C13F0Transport
open scoped Classical
set_option autoImplicit false

private theorem connected_small {V : Type} [Fintype V] (G : SimpleGraph V)
    (room : 3≤Fintype.card V) (deletion : DeletionConnected G) :
    ∀ S : Set V,S.ncard<2 → (G.induce Sᶜ).Connected := by
  classical
  intro S size
  by_cases empty : S=∅
  · subst S
    let W := ↥((∅ : Set V)ᶜ)
    let J := G.induce ((∅ : Set V)ᶜ)
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let : Nonempty W := ⟨⟨Classical.choice (inferInstance : Nonempty V),by simp⟩⟩
    change J.Connected
    apply SimpleGraph.Connected.mk
    intro a b
    obtain ⟨z,za,zb⟩ : ∃ z : V,z≠a.val ∧ z≠b.val := by
      by_contra! no
      have sub : (Finset.univ : Finset V)⊆{a.val,b.val} := by
        intro z _
        by_cases h : z=a.val
        · simp [h]
        simp [no z h]
      have count := Finset.card_le_card sub
      have cap := Finset.card_insert_le a.val ({b.val} : Finset V)
      simp at cap count
      omega
    obtain ⟨P⟩ := deletion z ⟨a.val,za.symm⟩ ⟨b.val,zb.symm⟩
    let f : (G.induce ({z}ᶜ : Set V)) →g J := ⟨fun v=>⟨v.val,by simp⟩,fun e=>e⟩
    exact (P.map f).reachable
  have one : S.ncard=1 := by
    have positive : S.ncard≠0 := fun z=>empty ((Set.ncard_eq_zero).mp z)
    omega
  obtain ⟨v,rfl⟩ := Set.ncard_eq_one.mp one
  exact deletion v

private theorem ear {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rim G)
    (large : 12<Fintype.card V) (deletion : DeletionConnected G)
    (minimum : ∀ v,6≤(G.neighborSet v).ncard) :
    ∃ a b : Fin 12,a≠b ∧ ∃ E : G.Walk (R.vertex a) (R.vertex b),
      E.IsPath ∧ 2≤E.length ∧ C13RimEars.Clean R E := by
  classical
  obtain ⟨w,outside⟩ : ∃ w : V,w∉Set.range R.vertex := by
    by_contra! every
    exact (not_le_of_gt large) (by simpa using Fintype.card_le_of_surjective R.vertex every)
  obtain ⟨v,adj⟩ : ∃ v,G.Adj w v := by
    by_contra! noEdge
    have empty : G.neighborSet w=∅ := Set.eq_empty_iff_forall_notMem.mpr noEdge
    have n := minimum w
    rw [empty,Set.ncard_empty] at n
    omega
  by_cases onRim : v∈Set.range R.vertex
  · obtain ⟨i,rfl⟩ := onRim
    obtain ⟨j,ne,E,path,len,clean⟩ := C13RimEars.from_attachment R deletion i outside adj.symm
    exact ⟨i,j,ne,E,path,len,clean⟩
  obtain ⟨i,j,ne,E,path,len,clean⟩ := C13RimEars.from_edge R
    (connected_small G (by omega) deletion) adj outside onRim
  exact ⟨i,j,ne,E,path,by omega,clean⟩

macro "stopRimWalk%":term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13RimGeometry `Erdos556External.C13RimGeometry.walk_of_indices))

theorem stability_stop : StopsBefore15.{0} := by
  classical
  intro V finite low high G deletion ceiling dense stopped noThree
  obtain ⟨R⟩ := C13LabelledRim.twelve G (by omega) deletion ceiling dense
  let J := G.comap R.vertex
  have jMinimum : ∀ v,6≤J.degree v := C13RimInputs.degree G (by omega) deletion ceiling stopped R
  have jTriangles := C13RimInputs.triangles G (by omega) deletion ceiling stopped R
  have minimum (v : V) : 6≤(G.neighborSet v).ncard := by
    by_contra! small
    obtain ⟨w,edge,overlap,kept⟩ := C13ContractibleEdge.admissible_of_low_degree G low deletion v (by omega)
    exact stopped ⟨v,w,edge,overlap,kept⟩
  by_contra noKernel
  have chooseEdge (H : SimpleGraph (Fin 12)) (incl : J≤H)
      (incomplete : ¬∀ (u v : Fin 12),u≠v → H.Adj u v) :
      ∃ u v : Fin 12,u≠v ∧ ¬H.Adj u v ∧ 13≤H.degree u+H.degree v := by
    by_contra! absent
    have closed (u v : Fin 12) (ne : u≠v) (missing : ¬H.Adj u v) : H.degree u+H.degree v≤12 :=
      by have h := absent u v ne missing;omega
    have hMin (v : Fin 12) : 6≤H.degree v := (jMinimum v).trans (J.degree_le_of_le incl)
    have rimEdge (i : Fin 12) : H.Adj i (i+1) := incl (R.step i)
    have triangles (i : Fin 12) : 5≤({w : Fin 12 | H.Adj i w ∧ H.Adj (i+1) w} : Set (Fin 12)).ncard := by
      apply (jTriangles i).trans (Set.ncard_le_ncard ?_)
      intro w h
      exact ⟨incl h.1,incl h.2⟩
    rcases upper_size H hMin closed incomplete with zero|two|four|six
    · exact C13RimRuns.upper_not_empty H hMin closed rimEdge triangles zero
    · obtain ⟨shape⟩ := C13RimTwoBlocks.split H hMin closed rimEdge triangles two
      obtain ⟨view⟩ := C13SplitRim.view R H jMinimum incl closed shape
      exact C13SplitRim.exclude view (by omega) deletion ceiling noThree
    · exact C13RimFourExcluded.upper_not_four H hMin closed rimEdge triangles four
    obtain ⟨cut⟩ := C13BipartiteRim.cut_of_six R H jMinimum incl closed six
    exact noKernel (C13BipartiteRim.kernel_of_cut cut (by omega)
      (connected_small G (by omega) deletion) ceiling minimum)
  obtain ⟨a,b,ne,E,ep,el,clean⟩ := ear R (by omega) deletion minimum
  obtain ⟨H⟩ := HamiltonConnectedClosure.prescribed J (by decide) b a ne.symm (by
    intro H included incomplete
    simpa using chooseEdge H included incomplete)
  let P : Path G.Adj (11+1) :=
    ⟨R.vertex ∘ H.vertex,R.vertex.injective.comp H.vertex.injective,by
      intro i
      exact H.edge i.val (by
        have hi := i.isLt
        change i.val+1<12
        omega)⟩
  obtain ⟨W,length,vertices⟩ := stopRimWalk% P
  have atStart : P.vertex ⟨0,by decide⟩=R.vertex b := congrArg R.vertex H.starts
  have atEnd : P.vertex ⟨11,by decide⟩=R.vertex a := congrArg R.vertex H.ends
  let Q := W.copy atStart atEnd
  have support : Q.support=List.ofFn P.vertex := (Walk.support_copy _ _ _).trans vertices
  have qPath : Q.IsPath := by
    rw [Walk.isPath_def,support]
    exact List.nodup_ofFn_ofInjective P.injective
  apply C13RimEars.forbidden R ceiling (fun eq=>ne (R.vertex.injective eq)) E Q ep clean qPath
  · intro v mem
    rw [support] at mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact ⟨H.vertex i,rfl⟩
  rw [show Q.length=11 from (Walk.length_copy _ _ _).trans length]
  omega

#check stability_stop
#print axioms stability_stop
end Erdos556External.C13StabilityStop
