module
import all RamseyC11.TriangleSevenEarLifts
import Lean
import all RamseyC11.SevenEdgeEars.Part04
import all RamseyC11.SevenEdgeEars.Part05
import all RamseyC11.SevenEdgeEars.Part06
import all RamseyC11.SevenEdgeEars.Part01
import all RamseyC11.SevenEdgeEars.Part02
import all RamseyC11.SevenEdgeEars.Part03

import all RamseyC11.SevenEdgeEars.Part07Segment002


import all RamseyC11.SevenEdgeEars.Part07Segment003ContextFamily01
import all RamseyC11.SevenEdgeEars.Part07Segment003ContextFamily02
import all RamseyC11.SevenEdgeEars.Part07Segment003ContextFamily03
import all RamseyC11.SevenEdgeEars.Part07Segment003ContextFamily04

section
namespace RamseyC11.CliqueProfiles.Ear3Length7

open RamseyC9 K6EarCores SixEarExtension

theorem index_of_summary_map (P : CliqueBoxPlan q e l u)
    {index : Array (CliqueSeedSummary (q+e))}
    (same : P.seeds.map CliqueBoxSeed.summary = index) :
    checkSeedIndex P index = true := by
  rw [← same]
  apply List.all_eq_true.mpr
  intro i _
  simp only [Array.getElem?_map, decide_true]

theorem local_receipt_excludes {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {core : Nat}
    {keys : List Nat} {localRows : List LocalLiftReceipt}
    (same : localRows.map (fun row => row.record.core) = keys.map (fun c => c % 2^36))
    (kept : keys.contains core = true)
    (correct : ∀ i j, packedGraph core i j = true ↔ G.Adj (f i) (f j))
    (noFour : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 6 8) : False := by
  have key : core ∈ keys := by simpa using kept
  have member : core % 2^36 ∈ localRows.map (fun row => row.record.core) :=
    same.symm ▸ List.mem_map.mpr ⟨core, key, rfl⟩
  obtain ⟨row, _, eq⟩ := List.mem_map.mp member
  obtain ⟨P⟩ := exists_attachmentFrame (fun i : Fin 9 => f i.castSucc)
    (fun i j eq => Fin.castSucc_inj.mp (F.injective eq))
  exact row.record.excluded row.seeds h P (by rw [eq]; exact prefixNine correct) noFour absent row.checked

end RamseyC11.CliqueProfiles.Ear3Length7
end

section
namespace RamseyC11.CliqueProfiles.SevenBitmap

open RamseyC9 SixEarExtension K6EarCores

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def plane (i : Fin 9) : Nat :=
  #[8938538619961731399716016665470564084986243880394928918482374295814509353382364651201249532111268951793354572124324033902502588541297713297622432670722730, 10726246343954077679659219998564676901983492656473914702178849154977411224058837581441499438533522742152025486549188840683003106249557255957146919204867276, 12619113345828326681952023527723149296451167831145782002563351947032248498892750095813528751215909108414147631234339812568238948528890889361349316711608560, 13355637471071225126423931515722554897411352724014212858744092333045803858750303603351283347590378511628981150567083381395178964979993470452478654262869760, 13407603346151304507647333602124270744930157291580986197148043437687863763597662002711256755796972443613438635551055889478487182262900810351549134401372160, 13407807926820848549984871490950625460264621687587329935306297008442977448960781863686381587396241115434734742314166555940848600484775015044616064818216960, 13407807929942597098847186273910239236969444018900783322580063136098668673514857287274768220802268387129003177701362428774192761570871467260109520434626560, 13407807929942597099574024998205846127439963814395998898511282403621620416268583029620646167694378705270794824322841769944638336182637648515027502377205760, 13407807929942597099574024998205846127479365820592393377723561443721764030073431184712636981971479856705023170278632780869088242247907112362425735876444160][i]

def multiple : Nat := 13407807929942597099574024998205846127479365820592393377723561443721764030073431184712636981971479856705023170278632440586721321309443630541074226103647976

theorem plane_spec (i : Fin 9) (m : Fin 512) :
    (plane i).testBit m.val = m.val.testBit i.val :=
  (by decide +kernel : ∀ (i : Fin 9) (m : Fin 512),
    (plane i).testBit m.val = m.val.testBit i.val) i m

theorem multiple_spec (m : Fin 512) :
    multiple.testBit m.val = decide (1 < (nineMarked m.val).length) :=
  (by decide +kernel : ∀ m : Fin 512,
    multiple.testBit m.val = decide (1 < (nineMarked m.val).length)) m

def union (xs : List Nat) : Nat := xs.foldr (· ||| ·) 0

theorem union_hit {m : Nat} {xs : List Nat} (hit : (union xs).testBit m = true) :
    ∃ x ∈ xs, x.testBit m = true := by
  induction xs with
  | nil => simp [union] at hit
  | cons a xs ih =>
    change (a ||| union xs).testBit m = true at hit
    rw [Nat.testBit_or, Bool.or_eq_true] at hit
    rcases hit with yes | yes
    · exact ⟨a, by simp, yes⟩
    · obtain ⟨b, mem, good⟩ := ih yes
      exact ⟨b, List.mem_cons_of_mem _ mem, good⟩

def supersets (basis : Nat) : Nat :=
  ((nineMarked basis).map plane).foldr (· &&& ·) (2^512-1)

theorem supersets_sound {basis : Nat} (bound : basis < 512) (m : Fin 512)
    (hit : (supersets basis).testBit m.val = true) : packedSubset basis m.val := by
  have each (xs : List (Fin 9)) (ok : ((xs.map plane).foldr (· &&& ·) (2^512-1)).testBit m.val = true) :
      ∀ i ∈ xs, m.val.testBit i.val = true := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      change (plane i &&& (xs.map plane).foldr (· &&& ·) (2^512-1)).testBit m.val = true at ok
      rw [Nat.testBit_and, Bool.and_eq_true, plane_spec] at ok
      intro j mem
      rcases List.mem_cons.mp mem with rfl | after
      · exact ok.1
      · exact ih ok.2 j after
  apply subset_bits.mpr
  intro i yes
  have range : i < 9 := by
    by_cases hi : i < 9
    · exact hi
    have big : 2^9 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    have t : basis < 2^i := Nat.lt_of_lt_of_le bound big
    rw [Nat.testBit_lt_two_pow t] at yes
    contradiction
  exact each (nineMarked basis) (by simpa only [supersets] using hit) ⟨i,range⟩ (List.mem_filter.mpr ⟨List.mem_finRange _,yes⟩)

theorem lift_mono {core lo hi : Nat} (width : core < 2^36) (incl : packedSubset lo hi) :
    packedSubset (nineLift core lo) (nineLift core hi) := by
  apply subset_bits.mpr
  intro i bit
  by_cases low : i<36
  · simpa only [nineLift,Nat.testBit_two_pow_mul_add _ width,low,ite_true] using bit
  · simp only [nineLift,Nat.testBit_two_pow_mul_add _ width,low,ite_false] at bit ⊢
    exact subset_bits.mp incl _ bit

theorem needed_hit (m : Fin 512) (labels : Profile 9) (short : Bool)
    {i : Fin 9} (mem : i ∈ labels) (touch : m.val.testBit i.val = true)
    (many : short = false → 1 < (nineMarked m.val).length) :
    ((union (labels.map plane)) &&& (if short then 2^512-1 else multiple)).testBit m.val = true := by
  have from_label : (union (labels.map plane)).testBit m.val=true := by
    induction labels with
    | nil => simp at mem
    | cons a xs ih =>
      change (plane a ||| union (xs.map plane)).testBit m.val=true
      rw [Nat.testBit_or,Bool.or_eq_true]
      rcases List.mem_cons.mp mem with rfl|rest
      · exact Or.inl ((plane_spec _ _).trans touch)
      · exact Or.inr (ih rest)
  rw [Nat.testBit_and,Bool.and_eq_true]
  refine ⟨from_label,?_⟩
  cases short with
  | false => simpa [multiple_spec] using many rfl
  | true =>
      change (2^512-1).testBit m.val=true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true m.isLt

end RamseyC11.CliqueProfiles.SevenBitmap
end

section
namespace RamseyC11.CliqueProfiles.SevenBitmap

open RamseyC9 SixEarExtension K6EarCores

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 8192

/-- Ears and cliques cover every extension of their required edges.
A density witness is used at its certified exact mask. -/
structure ShortRow where
  core : Nat
  labels : Profile 9
  missing : Bool
  ears : List Nat
  cliques : List Nat
  seedsAt : List (Nat × Nat)

private def ShortRow.needed (A : ShortRow) : Nat :=
  union (A.labels.map plane) &&& (if A.missing then 2^512-1 else multiple)

private def ShortRow.cover (A : ShortRow) : Nat :=
  union (A.ears.map (fun w => supersets (earSupport w)) ++
    A.cliques.map (fun w => supersets (w % 512)) ++
    A.seedsAt.map (fun p => 2^p.1))

private def ShortRow.header (A : ShortRow) : Bool :=
  if A.missing then A.labels.length==1
  else decide A.labels.Nodup && decide (32 < (A.labels.map (fun i => 9-packedDegree A.core i)).sum)

private def ShortRow.valid (A : ShortRow) (seeds : Array TriangleSevenLiftSeed) : Bool :=
  (A.ears.all (supportedEar (q:=3) (by decide) 6 8 A.core) &&
    A.cliques.all (fun w => recordedClique 10 4 (nineLift A.core (w % 512)) w)) &&
    A.seedsAt.all (fun p =>
      (seeds[p.2]?.map (fun s => s.covers (nineLift A.core p.1) (nineLift A.core p.1))).getD false)

def ShortRow.checked (A : ShortRow) (seeds : Array TriangleSevenLiftSeed) : Bool :=
  (decide (A.core < 2^36) && A.header) && A.valid seeds && ((A.cover &&& A.needed) == A.needed)

private theorem ShortRow.forbid {G : Graph n} (h : MinimalDensityCounterexample G)
    (A : ShortRow) (seeds : Array TriangleSevenLiftSeed) {f : Fin 9 → Fin n}
    (F : AttachmentFrame f) (correct : ∀ i j, packedGraph A.core i j = true ↔ G.Adj (f i) (f j))
    (noFour : ¬ G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 6)) 6 8)
    (width : A.core < 2^36) (valid : A.valid seeds = true)
    {x : Fin n} (out : x ∈ F.out) (m : Fin 512)
    (bits : ∀ i : Fin 9, m.val.testBit i.val = true ↔ G.Adj x (f i))
    (hit : A.cover.testBit m.val = true) : False := by
  obtain ⟨⟨allEars,allCliques⟩,allSeeds⟩ :=
    Bool.and_eq_true_iff.mp valid |>.imp Bool.and_eq_true_iff.mp id
  obtain ⟨word,mem,yes⟩ := union_hit hit
  let label : Fin 10 → Fin n := Fin.lastCases x f
  have inj : Function.Injective label := injective_lastCases x F.injective
    (fun j e => F.fresh _ out j e.symm)
  obtain ⟨E⟩ := exists_attachmentFrame label inj
  have edges := liftNine_preserves width correct m.val bits
  have lack : NoEarAtLengths G (fun i : Fin 3 => label (i.castLE (by decide : 3≤10))) 6 8 := by
    have eq (i : Fin 3) :
        (i.castLE (by decide : 3≤10) : Fin 10) = (i.castAdd 6 : Fin 9).castSucc := Fin.ext rfl
    simpa only [label,eq,Fin.lastCases_castSucc] using absent
  simp only [List.mem_append] at mem
  rcases mem with (inEar | inClique) | inSeed
  · obtain ⟨w,used,eq⟩ := List.mem_map.mp inEar
    have good := List.all_eq_true.mp allEars w used
    have sub : packedSubset (earSupport w) m.val :=
      supersets_sound (by unfold earSupport; exact Nat.mod_lt _ (by decide)) m (eq ▸ yes)
    exact supportedEar_excludes (by decide : 3≤10) 6 8 E.injective width
      (fun i j near => (edges i j).mp near) (by simpa using lack) sub good
  · obtain ⟨w,used,eq⟩ := List.mem_map.mp inClique
    have good := List.all_eq_true.mp allCliques w used
    have sub : packedSubset (w%512) m.val :=
      supersets_sound (Nat.mod_lt _ (by decide)) m (eq ▸ yes)
    exact noFour (recordedClique_sound E good
      (fun i j near => (edges i j).mp (packedGraph_mono (lift_mono width sub) near)))
  · obtain ⟨p,used,eq⟩ := List.mem_map.mp inSeed
    have eqMark : p.1 = m.val := by
      have hit : (2^p.1).testBit m.val=true := eq ▸ yes
      rw [Nat.testBit_two_pow] at hit
      exact of_decide_eq_true hit
    have good := List.all_eq_true.mp allSeeds p used
    cases find : seeds[p.2]? with
    | none => simp [find] at good
    | some seed =>
      have sub : packedSubset (nineLift A.core m.val) (nineLift A.core m.val) :=
        subset_bits.mpr (fun _ e => e)
      exact seed.rejects h (by decide) E sub sub edges (by simpa using lack)
        (by simpa [find,eqMark] using good)

theorem ShortRow.excluded {G : Graph n} (h : MinimalDensityCounterexample G)
    (A : ShortRow) (seeds : Array TriangleSevenLiftSeed) {f : Fin 9 → Fin n}
    (F : AttachmentFrame f) (correct : ∀ i j, packedGraph A.core i j = true ↔ G.Adj (f i) (f j))
    (noFour : ¬ G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 6)) 6 8)
    (checked : A.checked seeds = true) : False := by
  classical
  obtain ⟨⟨⟨width,shape⟩,valid⟩,bitmap⟩ := Bool.and_eq_true_iff.mp checked |>.imp
    (fun t => Bool.and_eq_true_iff.mp t |>.imp Bool.and_eq_true_iff.mp id) id
  have ⟨_,degrees⟩ := packed_edge_degree_eq correct
  have excludes (x : Fin n) (hx : x∈F.out) (i : Fin 9) (hi : i∈A.labels)
      (link : G.Adj x (f i)) (many : A.missing = false → 1 < (externalProfile (G:=G) f x).length) :
      False := by
    let word := bitWord 9 (fun j => (externalProfile (G:=G) f x).contains j)
    let m : Fin 512 := ⟨word,bitWord_lt _⟩
    have bits (j : Fin 9) : m.val.testBit j.val=true ↔ G.Adj x (f j) := by
      change word.testBit j.val=true ↔ G.Adj x (f j)
      rw [bitWord_bit]
      simp [externalProfile_mem]
    have same : nineMarked m.val = externalProfile (G:=G) f x := by
      unfold nineMarked
      apply List.filter_congr
      intro j _
      change word.testBit j.val = _
      rw [bitWord_bit]
      simp [externalProfile_mem]
    have hit : A.needed.testBit m.val = true :=
      needed_hit m A.labels A.missing hi ((bits i).mpr link) (by rw [same]; exact many)
    have cover : A.cover.testBit m.val = true := by
      have both := congrArg (fun b : Nat => b.testBit m.val) (eq_of_beq bitmap)
      rw [Nat.testBit_and,hit,Bool.and_true] at both
      exact both
    exact A.forbid h seeds F correct noFour absent (of_decide_eq_true width) valid hx m bits cover
  unfold ShortRow.header at shape
  split at shape
  · rename_i missing
    have positive : 0 < A.labels.length := by rw [eq_of_beq shape]; decide
    obtain ⟨i,hi⟩ := List.length_pos_iff_exists_mem.mp positive
    have cap : packedDegree A.core i ≤ 8 := by
      unfold packedDegree
      have eq : ((List.finRange 9).countP (packedGraph A.core i)) =
          ((List.finRange 9).erase i).countP (packedGraph A.core i) := by
        rw [(List.perm_cons_erase (List.mem_finRange i)).countP_eq]
        simp [packedGraph]
      rw [eq]
      have size := List.countP_le_length (p:=packedGraph A.core i) (l:=(List.finRange 9).erase i)
      rwa [List.length_erase_of_mem (List.mem_finRange i),List.length_finRange] at size
    obtain ⟨x,hx,seen⟩ := exists_label_neighbour F (minimum_degree_nine h)
      (show G.degreeIn (labelList f) (f i)≤8 from degrees i ▸ cap)
    exact excludes x hx i hi seen (fun z => by simp [missing] at z)
  · obtain ⟨nd,large⟩ := Bool.and_eq_true_iff.mp shape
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
      have one := (externalProfile_mem f x i).mpr (of_decide_eq_true first)
      have two := (externalProfile_mem f x j).mpr second
      have ndij : ([i,j] : List (Fin 9)).Nodup := by simp [ij]
      have atLeast := ndij.length_le_of_subset (show [i,j]⊆externalProfile (G:=G) f x from by
        intro y hy
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
        exact hy.elim (· ▸ one) (· ▸ two))
      exact excludes x out i hi (of_decide_eq_true first) (fun _ => by simp only [List.length_cons,List.length_nil] at atLeast; omega)
    have cap := length_disjoint_bubbles (of_decide_eq_true nd) N
      (fun i _ => F.nodup.filter _) (fun i _ x hx => (List.mem_filter.mp hx).1) apart
    have lo := sum_le_pointwise A.labels (fun i => 9-packedDegree A.core i)
      (fun i => (N i).length) lower
    have demand : 32 < (A.labels.map (fun i => 9-packedDegree A.core i)).sum := of_decide_eq_true large
    have size := F.size
    have nmax := h.orderUpper
    omega

#print axioms ShortRow.excluded

end RamseyC11.CliqueProfiles.SevenBitmap
end

