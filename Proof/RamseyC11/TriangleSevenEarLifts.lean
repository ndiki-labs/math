module
import all RamseyC11.CliqueEarChecking
import all RamseyC11.FiveClique.Part02
import all RamseyC11.FourClique.Part07

namespace RamseyC11.CliqueProfiles

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192

abbrev TriangleSevenLiftSeed := CliqueBoxSeed 10 3 6 8 (by decide)

structure TriangleSevenLift where
  core : Nat
  paths : PathTable 9
  ears : EarTable 9
  longWords : Array Nat
  labels : Profile 9
  mode : Nat
  kind : Nat
  selected : Profile 9
  tags : Array Nat

private def TriangleSevenLift.tag (A : TriangleSevenLift) (mask : Nat) : Nat :=
  (A.tags[mask/8]?.getD 0 >>> (16*(mask%8))) % 65536

private def TriangleSevenLift.rules (A : TriangleSevenLift) : ProfileRules 9 :=
  combinedRules A.paths A.ears

private def TriangleSevenLift.refined (A : TriangleSevenLift) : ProfileRules 9 where
  allowed := A.rules.allowed.filter (fun p => A.tag (bitWord 9 (fun i => p.contains i)) == 0)
  blocked := A.rules.blocked

private def TriangleSevenLift.earEntry (A : TriangleSevenLift) (mask : Nat) : Nat :=
  A.longWords[mask]?.getD 0

private def TriangleSevenLift.earEntries (A : TriangleSevenLift) : List Nat :=
  distinctEarEntries (fun mask => A.tag mask == 2) A.earEntry

private def TriangleSevenLift.checkTag (A : TriangleSevenLift) (seeds : Array TriangleSevenLiftSeed)
    (mask : Nat) : Bool :=
  let t := A.tag mask
  let word := nineLift A.core mask
  if t=0 then true
  else if t=1 then (nineMarked mask).any (fun i => (nineMarked mask).any (fun j => A.paths.has 9 i j))
  else if t=2 then (earSupport (A.earEntry mask) &&& mask) == earSupport (A.earEntry mask)
  else if t<4096 then recordedClique 10 4 word (t-3)
  else match seeds[t-4096]? with
    | none => false
    | some s => s.covers word word

private def TriangleSevenLift.checkedDemand (A : TriangleSevenLift) : Bool :=
  if A.mode=1 then A.labels.length==1 &&
    A.labels.all (fun i => decide (packedDegree A.core i≤8)) &&
    (List.range 512).all (fun marks =>
      !(A.labels.any (fun i => marks.testBit i.val)) || A.tag marks != 0)
  else if A.mode=2 then decide A.labels.Nodup &&
    decide (32 < (A.labels.map (fun i => 9-packedDegree A.core i)).sum) &&
    (List.range 512).all (fun marks =>
      !(A.labels.any (fun i => marks.testBit i.val)) || decide ((nineMarked marks).length≤1) || A.tag marks != 0)
  else
    let cert : Rejection 9 := ⟨A.core,A.paths,A.kind,A.selected⟩
    A.selected.all (fun i => decide (packedDegree A.core i≤8)) &&
      cert.budgetFor A.refined (packedEdges 9 A.core)

def TriangleSevenLift.checked (A : TriangleSevenLift) (seeds : Array TriangleSevenLiftSeed) : Bool :=
  decide (A.core<2^36) && (A.paths.checked A.core && A.ears.checkedFor (q:=3) (by decide : 3≤9) 6 8 A.core) &&
    ((List.range 512).all (A.checkTag seeds) &&
      A.earEntries.all (supportedEar (q:=3) (by decide) 6 8 A.core)) && A.checkedDemand

private theorem fourLiftProfile_checked (A : TriangleSevenLift) (seeds : Array TriangleSevenLiftSeed)
    {G : Graph n} (h : MinimalDensityCounterexample G) {f : Fin 9→Fin n} (F : AttachmentFrame f)
    (correct : ∀ i j, packedGraph A.core i j=true ↔ G.Adj (f i) (f j))
    (noFour : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 6)) 6 8)
    (checked : A.checked seeds=true) (x : Fin n) (hx : x∈F.out) :
    A.tag (bitWord 9 (fun i => (externalProfile (G:=G) f x).contains i))=0 := by
  classical
  let marks := bitWord 9 (fun i => (externalProfile (G:=G) f x).contains i)
  have fits : marks<512 := bitWord_lt _
  have bits (i : Fin 9) : marks.testBit i.val=true ↔ G.Adj x (f i) := by
    unfold marks
    rw [bitWord_bit]
    simpa using (externalProfile_mem f x i)
  have prefixChecks := (Bool.and_eq_true_iff.mp checked).1
  obtain ⟨⟨width,paths⟩,⟨tags,earWords⟩⟩ := (Bool.and_eq_true_iff.mp prefixChecks).imp
    Bool.and_eq_true_iff.mp Bool.and_eq_true_iff.mp
  have test := List.all_eq_true.mp tags marks (List.mem_range.mpr fits)
  unfold TriangleSevenLift.checkTag at test
  dsimp only at test
  split at test
  · assumption
  · have impossible : False := by
      split at test
      · obtain ⟨a,atA,more⟩ := List.any_eq_true.mp test
        obtain ⟨b,atB,path⟩ := List.any_eq_true.mp more
        have near (i : Fin 9) (hi : i∈nineMarked marks) : G.Adj x (f i) :=
          (bits i).mp (List.mem_filter.mp hi).2
        exact A.paths.no_link F (fun i j => (correct i j).mp) (Bool.and_eq_true_iff.mp paths).1 h.restrictions.noCycle
          (d:=0) (by decide) ⟨Graph.SimplePath.single G x,fun _ => hx⟩ (near b atB) (near a atA) path
      · let label : Fin 10→Fin n := Fin.lastCases x f
        have inj : Function.Injective label := injective_lastCases x F.injective
          (fun j e => F.fresh _ hx j e.symm)
        obtain ⟨E⟩ := exists_attachmentFrame label inj
        have adj := liftNine_preserves (of_decide_eq_true width) correct marks bits
        have lack : NoEarAtLengths G (fun i : Fin 3 => label (i.castAdd 7)) 6 8 := by
          have eq (i : Fin 3) :
              (i.castAdd 7 : Fin 10)=(i.castAdd 6 : Fin 9).castSucc := Fin.ext rfl
          simpa only [label,eq,Fin.lastCases_castSucc] using absent
        split at test
        · rename_i earTag
          have entry : A.earEntry marks ∈ A.earEntries :=
            distinctEarEntries_mem fits (beq_iff_eq.mpr earTag)
          have valid := List.all_eq_true.mp earWords _ entry
          exact supportedEar_excludes (by decide : 3≤10) 6 8 E.injective
            (of_decide_eq_true width) (fun i j edge => (adj i j).mp edge) lack
            (eq_of_beq test) valid
        · split at test
          · exact noFour (recordedClique_sound E test
              (fun i j link => (adj i j).mp link))
          · split at test
            · contradiction
            · rename_i s _
              have sub : packedSubset (nineLift A.core marks) (nineLift A.core marks) := by
                apply subset_bits.mpr
                exact fun _ e => e
              exact s.rejects h (by decide) E sub sub adj lack test
    exact impossible.elim

theorem TriangleSevenLift.excluded (A : TriangleSevenLift) (seeds : Array TriangleSevenLiftSeed)
    {G : Graph n} (h : MinimalDensityCounterexample G) {f : Fin 9→Fin n} (F : AttachmentFrame f)
    (correct : ∀ i j, packedGraph A.core i j=true ↔ G.Adj (f i) (f j))
    (noFour : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 6)) 6 8)
    (checked : A.checked seeds=true) : False := by
  classical
  have tag (x : Fin n) (hx : x∈F.out) := fourLiftProfile_checked A seeds h F correct noFour absent checked x hx
  have ⟨edges,degrees⟩ := packed_edge_degree_eq correct
  have test := (Bool.and_eq_true_iff.mp checked).2
  have locate (x : Fin n) (i : Fin 9) (seen : G.Adj x (f i)) :
      (bitWord 9 (fun j => (externalProfile (G:=G) f x).contains j)).testBit i.val=true := by
    rw [bitWord_bit]
    simpa using (externalProfile_mem f x i).mpr seen
  have fits (x : Fin n) :
      bitWord 9 (fun j => (externalProfile (G:=G) f x).contains j)<512 := bitWord_lt _
  have has (x : Fin n) (i : Fin 9) (hi : i∈A.labels) (seen : G.Adj x (f i)) :
      (A.labels.any (fun j => (bitWord 9 (fun a => (externalProfile (G:=G) f x).contains a)).testBit j.val))=true :=
    List.any_eq_true.mpr ⟨i,hi,locate x i seen⟩
  have profileOf (x : Fin n) :
      nineMarked (bitWord 9 (fun i => (externalProfile (G:=G) f x).contains i)) =
        externalProfile (G:=G) f x := by
    unfold nineMarked
    apply List.filter_congr
    intro i _
    rw [bitWord_bit]
    simp [externalProfile_mem]
  unfold TriangleSevenLift.checkedDemand at test
  split at test
  · obtain ⟨⟨one,common⟩,forbid⟩ := Bool.and_eq_true_iff.mp test |>.imp Bool.and_eq_true_iff.mp id
    have positive : 0 < A.labels.length := by rw [eq_of_beq one]; decide
    obtain ⟨i,hi⟩ := List.length_pos_iff_exists_mem.mp positive
    obtain ⟨x,hx,seen⟩ := exists_label_neighbour F (minimum_degree_nine h)
      (show G.degreeIn (labelList f) (f i)≤8 from
        degrees i ▸ of_decide_eq_true (List.all_eq_true.mp common i hi))
    have demand := List.all_eq_true.mp forbid _ (List.mem_range.mpr (fits x))
    rw [has x i hi seen,tag x hx] at demand
    contradiction
  split at test
  · obtain ⟨⟨nd,large⟩,only⟩ := Bool.and_eq_true_iff.mp test |>.imp Bool.and_eq_true_iff.mp id
    let N (i : Fin 9) := F.out.filter (fun x => decide (G.Adj x (f i)))
    have lower (i : Fin 9) (_hi : i∈A.labels) : 9-packedDegree A.core i≤(N i).length := by
      have d := minimum_degree_nine h (f i)
      rw [F.degree_split,degrees] at d
      have point : (N i).length=G.degreeIn F.out (f i) := by
        unfold N Graph.degreeIn
        rw [List.countP_eq_length_filter]
        congr 1
        apply List.filter_congr
        intro x _
        exact Bool.eq_iff_iff.mpr ⟨fun y => decide_eq_true (G.symmetric (of_decide_eq_true y)),
          fun y => decide_eq_true (G.symmetric (of_decide_eq_true y))⟩
      omega
    have apart (i : Fin 9) (hi : i∈A.labels) (j : Fin 9) (_hj : j∈A.labels) (ij : i≠j) :
        ∀ x∈N i, x∉N j := by
      intro x xi xj
      obtain ⟨out,first⟩ := List.mem_filter.mp xi
      have second : G.Adj x (f j) := of_decide_eq_true (List.mem_filter.mp xj).2
      have demand := List.all_eq_true.mp only _ (List.mem_range.mpr (fits x))
      rw [has x i hi (of_decide_eq_true first),tag x out,profileOf x] at demand
      have maxOne : (externalProfile (G:=G) f x).length≤1 := by
        simpa using demand
      have one := (externalProfile_mem f x i).mpr (of_decide_eq_true first)
      have two := (externalProfile_mem f x j).mpr second
      have ndij : ([i,j] : List (Fin 9)).Nodup := by simp [ij]
      have atLeast := ndij.length_le_of_subset (show [i,j]⊆externalProfile (G:=G) f x from by
        intro y hy
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
        exact hy.elim (· ▸ one) (· ▸ two))
      simp only [List.length_cons,List.length_nil] at atLeast
      omega
    have cap := length_disjoint_bubbles (of_decide_eq_true nd) N
      (fun i _ => F.nodup.filter _) (fun i _ x hx => (List.mem_filter.mp hx).1) apart
    have lo := sum_le_pointwise A.labels (fun i => 9-packedDegree A.core i)
      (fun i => (N i).length) lower
    have demand : 32 < (A.labels.map (fun i => 9-packedDegree A.core i)).sum := of_decide_eq_true large
    have size := F.size
    have nmax := h.orderUpper
    omega
  · let cert : Rejection 9 := ⟨A.core,A.paths,A.kind,A.selected⟩
    obtain ⟨cap,budget⟩ := Bool.and_eq_true_iff.mp test
    have paths := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1).2
    have original := combinedRules_sound_for (by decide : 3≤9) F
      (fun i j => (correct i j).mp) (Bool.and_eq_true_iff.mp paths).1
      (Bool.and_eq_true_iff.mp paths).2 h.restrictions.noCycle absent
    have sound : ProfileSound (G:=G) F A.refined :=
      ⟨fun x hx => List.mem_filter.mpr ⟨original.admitted x hx,beq_iff_eq.mpr (tag x hx)⟩,
       original.block,original.blockMarked⟩
    exact cert.excludedUsing h F (by decide) sound (by rw [edges]; exact Nat.le_refl _)
      (fun i hi => degrees i ▸ of_decide_eq_true (List.all_eq_true.mp cap i hi)) budget

end RamseyC11.CliqueProfiles
