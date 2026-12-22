module
public meta import Lean.PrivateName
import all C13StabilityStop

/-! Christian Hissibini, private. The terminal twelve-rim argument
depends on the degree floor, the clean exterior and the cut structure. -/
namespace Erdos556External.C13CommonStop

open SimpleGraph Erdos556.OddWindows C13StabilityRecruitment C13RimGeometry
open C13RimClosureStructure C13F0Transport
open scoped Classical
set_option autoImplicit false

macro "c13Stopped%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13StabilityStop name.getId))

macro "commonStopRimWalk%":term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13RimGeometry `Erdos556External.C13RimGeometry.walk_of_indices))

theorem from_rim {V : Type} [Fintype V] (G : SimpleGraph V) (large : 12<Fintype.card V)
    (deletion : DeletionConnected G) (ceiling : CycleCeiling G) (stopped : ¬Admissible G)
    (noThree : NoThreeComponents G) (R : Rim G) (minimum : ∀ v,6≤(G.neighborSet v).ncard) :
    Nonempty (Kernel G) := by
  classical
  let J := G.comap R.vertex
  have jMinimum : ∀ v,6≤J.degree v := C13RimInputs.degree G (by omega) deletion ceiling stopped R
  have jTriangles := C13RimInputs.triangles G (by omega) deletion ceiling stopped R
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
      ((c13Stopped% Erdos556External.C13StabilityStop.connected_small) G (by omega) deletion) ceiling minimum)
  obtain ⟨a,b,ne,E,ep,el,clean⟩ := (c13Stopped% Erdos556External.C13StabilityStop.ear) R (by omega) deletion minimum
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
  obtain ⟨W,length,vertices⟩ := commonStopRimWalk% P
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


#print axioms from_rim
end Erdos556External.C13CommonStop
