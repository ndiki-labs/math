module
import all RamseyC11.SevenEdgeEars.Part07
import all RamseyC11.SevenEdgeEars.Part01
import all RamseyC11.SevenEdgeEars.Part02
import all RamseyC11.SevenEdgeEars.Part03

import all RamseyC11.SevenEdgeEars.Part08Segment001
import all RamseyC11.SevenEdgeEars.Part08Segment002
import all RamseyC11.SevenEdgeEars.Part08Segment003
import all RamseyC11.SevenEdgeEars.Part08Segment004
import all RamseyC11.SevenEdgeEars.Part08Segment005


section
namespace RamseyC11

open RamseyC9 CliqueProfiles K6EarCores SixEarExtension

/-- The ten-vertex core of a seven-edge ear, and all possible attachments
at a single additional vertex, contradict the hereditary cut. -/
theorem no_triangle_seven_ear {G : Graph n} (h : MinimalDensityCounterexample G)
    {c : Fin 3→Fin n} (A : AttachmentFrame c) (noFour : ¬G.ContainsClique 4)
    (clique : ∀ i j, i≠j → G.Adj (c i) (c j))
    (noEight : ¬ A.HasEarPath G 6) : ¬ A.HasEarPath G 5 := by
  rintro ⟨u,w,a,b,ab,ua,wb,P,loc⟩
  obtain ⟨F⟩ := exists_attachmentFrame _ (injection_on_extension A P.injective loc)
  let centre : Fin n := P.vertex 3
  have d := minimum_degree_nine h centre
  rw [F.degree_split] at d
  have centreCore : centre∈labelList (glueLabels c P.vertex) := List.mem_map.mpr
    ⟨Fin.natAdd 3 (3:Fin 6),List.mem_finRange _,by simp only [centre,glueLabels,Fin.addCases_right]⟩
  have int := G.degreeIn_le_pred_length centreCore
  have card : (labelList (glueLabels c P.vertex)).length=9 := by simp [labelList]
  rw [card] at int
  obtain ⟨y,hy,cy,_⟩ := G.neighbour_outside_given_list F.nodup [] (x:=centre) (by
    change 0<G.degreeIn F.out centre
    omega)
  let ext : Fin 7→Fin n := Fin.lastCases y P.vertex
  have extInj := injective_lastCases y P.injective (fun i e =>
    F.fresh y hy (Fin.natAdd 3 i) (by simpa [glueLabels] using e.symm))
  have extOut : ∀ i, ext i∈A.out := by
    intro i
    induction i using Fin.lastCases with
    | cast i => simpa only [ext,Fin.lastCases_castSucc] using loc i
    | last =>
      simp only [ext,Fin.lastCases_last]
      exact frame_mem_of_fresh A (fun i e => F.fresh y hy (i.castAdd 6)
        (by simpa [glueLabels] using e))
  obtain ⟨E⟩ := encode_clique_ear (G:=G) A ext extInj extOut 6 (by decide +kernel)
  have anchors : earEndsPresent (q:=3) E.core (0:Fin 7) 5=true := by
    apply E.ends ab
    · change G.Adj (ext ((0:Fin 6).castSucc)) (c a)
      simpa only [ext,Fin.lastCases_castSucc] using P.first.symm ▸ ua
    · change G.Adj (ext ((Fin.last 5).castSucc)) (c b)
      simpa only [ext,Fin.lastCases_castSucc] using P.last.symm ▸ wb
  have bits : ∀ k : Fin 45, (4432541532679:Nat).testBit k.val=true →
      ∃ i j : Fin 10, i≠j ∧ pairBit i j=k.val ∧
        ((i.val<3 ∧ j.val<3) ∨
          (i=6∧j=9) ∨
          ∃ p : Fin 5, i=Fin.natAdd 3 p.castSucc.castSucc ∧ j=Fin.natAdd 3 p.succ.castSucc) := by
    decide +kernel
  have floor : packedSubset 4432541532679 E.core := by
    apply subset_bits.mpr
    intro k hit
    by_cases small : k<45
    · obtain ⟨i,j,ne,idx,nature⟩ := bits ⟨k,small⟩ hit
      change pairBit i j=k at idx
      rw [← idx]
      have kept : packedGraph E.core i j=true := by
        rcases nature with ⟨si,sj⟩|⟨rfl,rfl⟩|⟨p,rfl,rfl⟩
        · let l : Fin 3 := ⟨i.val,si⟩
          let r : Fin 3 := ⟨j.val,sj⟩
          have il : l.castAdd 7=i := Fin.ext rfl
          have ir : r.castAdd 7=j := Fin.ext rfl
          rw [← il,← ir]
          exact E.clique clique (fun h => ne (il.symm.trans ((congrArg _ h).trans ir)))
        · apply (E.correct _ _).mpr
          change G.Adj (E.label (Fin.natAdd 3 ((3:Fin 6).castSucc)))
            (E.label (Fin.natAdd 3 (Fin.last 6)))
          simpa only [E.right,ext,Fin.lastCases_castSucc,Fin.lastCases_last] using cy
        · apply (E.correct _ _).mpr
          simpa only [E.right,ext,Fin.lastCases_castSucc] using P.consecutive p
      exact (Bool.and_eq_true_iff.mp kept).2
    · have bound : (4432541532679:Nat)<2^45 := by decide
      have larger : 2^45 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound larger)] at hit
      contradiction
  have upper := Nat.and_two_pow_sub_one_of_lt_two_pow E.bounded
  have ⟨Q⟩ := exists_attachmentFrame (fun i : Fin 3 => E.label (i.castAdd 7))
    (fun i j eq => Fin.ext (congrArg (fun p : Fin 10 => p.val) (E.frame.injective eq)))
  have full (i j : Fin 3) (ne : i≠j) : G.Adj (E.label (i.castAdd 7)) (E.label (j.castAdd 7)) :=
    (E.correct _ _).mp (E.clique clique ne)
  have absent := noEarAtLengths_of_forbidden Q (lo:=6) (hi:=8) (fun k len top => by
    by_cases eq : k=6
    · intro ear
      subst k
      obtain ⟨u,w,i,j,ij,ui,wj,Path,stay⟩ := ear
      have outside (x : Fin n) (hx : x∈Q.out) : x∈A.out :=
        frame_mem_of_fresh A (fun l hit => by
          obtain ⟨v,eq⟩ := E.permOnto l
          apply Q.fresh _ hx v
          simpa only [E.left,eq] using hit)
      exact noEight ⟨u,w,E.perm i,E.perm j,(fun eq=>ij (E.permInj eq)),
        by simpa only [E.left] using ui,by simpa only [E.left] using wj,Path,
        fun i => outside _ (stay i)⟩
    · exact no_long_clique_ear Q full h.restrictions.noCycle (by omega) top)
  exact Ear3Length7.covered_local h E.frame floor upper E.correct E.sorted anchors
    noFour absent

#print axioms no_triangle_seven_ear

end RamseyC11
end
