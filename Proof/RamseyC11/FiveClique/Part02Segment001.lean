module
import all RamseyC11.K5EarCertificate

section
namespace RamseyC11.CliqueProfiles

open RamseyC9

set_option maxRecDepth 4096

def liftedCore (core marks : Nat) : Nat := 2^45 * marks + core

def marked (mask : Nat) : Profile 10 :=
  (List.finRange 10).filter (fun i => mask.testBit i.val)

def interferes (T : PathTable 10) (mask : Nat) : Bool :=
  (marked mask).any (fun i => (marked mask).any (fun j => T.has 9 i j))

structure CertifiedLift (core : Nat) where
  marks : Nat
  witness : Rejection 11
  correct : witness.core = liftedCore core marks
  paths : witness.paths.checked witness.core = true
  budget : witness.budget (packedEdges 11 witness.core) = true
  required : ∀ i∈witness.selected, packedDegree witness.core i ≤ 8

structure SixEarLiftAtlas where
  core : Nat
  bounded : core < 2^45
  table : PathTable 10
  valid : table.checked core = true
  reports : List (CertifiedLift core)
  simple : List Nat
  labels : List (Fin 10)
  clique : ∀ i j : Fin 5, i≠j → packedGraph core (i.castAdd 5) (j.castAdd 5) = true

def SixEarLiftAtlas.covers (A : SixEarLiftAtlas) : Bool :=
  (List.range 1024).all (fun marks =>
    !(A.labels.any (fun i => marks.testBit i.val)) ||
    (marks &&& 31 == 31) || interferes A.table marks ||
    A.simple.contains marks || A.reports.any (fun item => item.marks == marks))

def SixEarLiftAtlas.singletonCapacity (A : SixEarLiftAtlas) : Bool :=
  decide A.labels.Nodup &&
    A.simple.all (fun marks => decide ((marked marks).length ≤ 1)) &&
    decide (31 < (A.labels.map (fun i => 9-packedDegree A.core i)).sum)

def SixEarLiftAtlas.missingLabel (A : SixEarLiftAtlas) : Bool :=
  match A.labels with
  | [i] => A.simple.isEmpty && decide (packedDegree A.core i ≤ 8)
  | _ => false

theorem lift_preserves {G : Graph n}
    {f : Fin 10→Fin n} {x : Fin n} {core : Nat} (bound : core < 2^45)
    (oldEdges : ∀ i j, packedGraph core i j=true ↔ G.Adj (f i) (f j))
    (marks : Nat) (bits : ∀ i : Fin 10, marks.testBit i.val=true ↔ G.Adj x (f i)) :
    ∀ (i j : Fin 11), packedGraph (liftedCore core marks) i j=true ↔
      G.Adj (Fin.lastCases x f i) (Fin.lastCases x f j) := by
  have old (i j : Fin 10) (ne : i ≠ j) : pairBit i.castSucc j.castSucc < 45 := by
    exact (show ∀ a b : Fin 10, a ≠ b → pairBit a.castSucc b.castSucc < 45 by decide) i j ne
  have entry (i : Fin 10) : pairBit i.castSucc (Fin.last 10) = 45+i.val := by
    exact (show ∀ i : Fin 10, pairBit i.castSucc (Fin.last 10) = 45+i.val by decide) i
  have distinct (i : Fin 10) : Fin.last 10 ≠ i.castSucc :=
    fun e => by have t := congrArg Fin.val e; change 10=i.val at t; have := i.isLt; omega
  have last (i : Fin 10) : packedGraph (liftedCore core marks) (Fin.last 10) i.castSucc=true ↔ G.Adj x (f i) := by
    rw [packedGraph_flip,packedGraph,decide_eq_true (Ne.symm (distinct i)),Bool.true_and,entry,liftedCore,
      Nat.testBit_two_pow_mul_add _ bound]
    simpa only [show ¬45+i.val<45 by omega,ite_false,show 45+i.val-45=i.val by omega] using bits i
  intro i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [Fin.lastCases_castSucc,Fin.lastCases_last]
  · simp [packedGraph,G.loopless]
  · exact last _
  · rw [← packedGraph_flip]
    exact (last _).trans ⟨G.symmetric,G.symmetric⟩
  · rename_i i j
    by_cases eq : i=j
    · subst j
      simp [packedGraph,G.loopless]
    · have neCast : i.castSucc ≠ j.castSucc := fun e => eq (Fin.castSucc_inj.mp e)
      have oldBit : pairBit i.castSucc j.castSucc = pairBit i j := rfl
      have both := oldEdges i j
      simp only [packedGraph,decide_eq_true eq,Bool.true_and] at both
      simpa only [packedGraph,decide_eq_true neCast,Bool.true_and,liftedCore,
        Nat.testBit_two_pow_mul_add _ bound,oldBit,show pairBit i j < 45 from old i j eq,ite_true] using both

private theorem marks_bits {G : Graph n} {f : Fin 10→Fin n} (x : Fin n) :
    ∃ marks < 1024, ∀ i : Fin 10, marks.testBit i.val=true ↔ G.Adj x (f i) := by
  classical
  refine ⟨bitWord 10 (fun i => decide (G.Adj x (f i))),bitWord_lt _,fun i => ?_⟩
  rw [bitWord_bit]
  exact ⟨of_decide_eq_true,decide_eq_true⟩

private theorem withoutFullClique {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10→Fin n} (F : AttachmentFrame f) (A : SixEarLiftAtlas)
    (correct : ∀ i j, packedGraph A.core i j=true ↔ G.Adj (f i) (f j))
    {x : Fin n} (hx : x∈F.out) (marks : Nat)
    (bits : ∀ i : Fin 10, marks.testBit i.val=true ↔ G.Adj x (f i)) :
    ¬ (marks &&& 31 == 31)=true := by
  intro all
  let clique (i : Fin 5) := f (i.castAdd 5)
  have inj : Function.Injective clique :=
    fun _ _ eq => Fin.ext (congrArg (fun i : Fin 10 => i.val) (F.injective eq))
  have meets (i : Fin 5) : marks.testBit i.val=true := by
    have b : (31:Nat).testBit i.val=true := (show ∀ i : Fin 5, (31:Nat).testBit i.val=true by decide) i
    have atBit := congrArg (fun x : Nat => x.testBit i.val) (eq_of_beq all)
    simpa [Nat.testBit_and,b] using atBit
  exact h.no_six_clique (G.contains_clique_of_complete_attachment clique inj
    (fun i j ne => (correct _ _).mp (A.clique i j ne)) x
    (fun i => (F.fresh _ hx _).symm) (fun i => (bits (i.castAdd 5)).mp (meets i)))

private theorem lifted_profile {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10→Fin n} (F : AttachmentFrame f) (A : SixEarLiftAtlas)
    (correct : ∀ i j, packedGraph A.core i j=true ↔ G.Adj (f i) (f j))
    (covered : A.covers=true) (x : Fin n) (hx : x∈F.out)
    {i : Fin 10} (iIn : i∈A.labels) (seen : G.Adj x (f i)) :
    ∃ marks∈A.simple, externalProfile (G:=G) f x = marked marks := by
  classical
  obtain ⟨marks,small,bits⟩ := marks_bits (G:=G) (f:=f) x
  have eq : externalProfile (G:=G) f x = marked marks := by
    unfold externalProfile marked
    exact List.filter_congr (fun j _ => by
      apply Bool.eq_iff_iff.mpr
      exact ⟨fun y => (bits j).mpr (of_decide_eq_true y),fun y => decide_eq_true ((bits j).mp y)⟩)
  have selected : A.labels.any (fun i => marks.testBit i.val) = true :=
    List.any_eq_true.mpr ⟨i,iIn,(bits i).mpr seen⟩
  have noCycle : ¬ interferes A.table marks=true := by
    intro yes
    obtain ⟨a,aa,test⟩ := List.any_eq_true.mp yes
    obtain ⟨b,bb,path⟩ := List.any_eq_true.mp test
    have near (j : Fin 10) (jMem : j∈marked marks) : G.Adj x (f j) :=
      (bits j).mp (List.mem_filter.mp jMem).2
    exact A.table.no_link F (fun i j => (correct i j).mp) A.valid h.restrictions.noCycle
      (d:=0) (by decide) ⟨Graph.SimplePath.single G x,fun _ => hx⟩ (near b bb) (near a aa) path
  have cases := List.all_eq_true.mp covered marks (List.mem_range.mpr small)
  simp only [selected,Bool.not_true,Bool.false_or,
    Bool.eq_false_iff.mpr (withoutFullClique h F A correct hx marks bits),
    Bool.eq_false_iff.mpr noCycle] at cases
  rcases Bool.or_eq_true_iff.mp cases with simple | complex
  · exact ⟨marks,by simpa using simple,eq⟩
  · obtain ⟨r,_,req⟩ := List.any_eq_true.mp complex
    let g : Fin 11→Fin n := Fin.lastCases x f
    have gIn : Function.Injective g :=
      injective_lastCases x F.injective (fun j e => F.fresh _ hx j e.symm)
    obtain ⟨U⟩ := exists_attachmentFrame g gIn
    have same : r.witness.core = liftedCore A.core marks := r.correct.trans (congrArg _ (eq_of_beq req))
    have adj : ∀ i j, packedGraph r.witness.core i j=true ↔ G.Adj (g i) (g j) := by
      rw [same]
      exact lift_preserves A.bounded correct marks bits
    obtain ⟨edges,degs⟩ := packed_edge_degree_eq adj
    exact (r.witness.excluded h U (by decide) (fun i j => (adj i j).mp) r.paths
      (by rw [edges]; exact Nat.le_refl _) (fun i hi => by rw [degs]; exact r.required i hi) r.budget).elim

theorem SixEarLiftAtlas.impossible {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10→Fin n} (F : AttachmentFrame f) (A : SixEarLiftAtlas)
    (correct : ∀ i j, packedGraph A.core i j=true ↔ G.Adj (f i) (f j))
    (covered : A.covers=true)
    (last : A.missingLabel=true ∨ A.singletonCapacity=true) : False := by
  classical
  obtain ⟨_,degrees⟩ := packed_edge_degree_eq correct
  cases last with
  | inl missing =>
    unfold SixEarLiftAtlas.missingLabel at missing
    split at missing
    · rename_i i iEq
      obtain ⟨empt,small⟩ := Bool.and_eq_true_iff.mp missing
      obtain ⟨x,hx,near⟩ := exists_label_neighbour F (minimum_degree_nine h)
        (i:=i) (by rw [degrees]; exact of_decide_eq_true small)
      have label : i∈A.labels := by simp [iEq]
      obtain ⟨q,present,_⟩ := lifted_profile h F A correct covered x hx label near
      simp [List.isEmpty_iff.mp empt] at present
    · contradiction
  | inr capacity =>
    obtain ⟨⟨nd,simple⟩,total⟩ := Bool.and_eq_true_iff.mp capacity |>.imp
      (Bool.and_eq_true_iff.mp) id
    let N (i : Fin 10) := F.out.filter (fun x => decide (G.Adj x (f i)))
    have lower (i : Fin 10) (hi : i∈A.labels) : 9-packedDegree A.core i≤(N i).length := by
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
    have apart (i : Fin 10) (hi : i∈A.labels) (j : Fin 10) (hj : j∈A.labels) (ij : i≠j) :
        ∀ x∈N i, x∉N j := by
      intro x xi xj
      obtain ⟨out,first⟩ := List.mem_filter.mp xi
      have second : G.Adj x (f j) := of_decide_eq_true (List.mem_filter.mp xj).2
      obtain ⟨marks,yes,eq⟩ := lifted_profile h F A correct covered x out hi (of_decide_eq_true first)
      have upper : (marked marks).length≤1 := of_decide_eq_true (List.all_eq_true.mp simple _ yes)
      have one : i∈marked marks := eq ▸ (externalProfile_mem f x i).mpr (of_decide_eq_true first)
      have two : j∈marked marks := eq ▸ (externalProfile_mem f x j).mpr second
      have ndij : ([i,j] : List (Fin 10)).Nodup := by simp [ij]
      have atLeast := ndij.length_le_of_subset (show [i,j]⊆marked marks from by
        intro y hy
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
        exact hy.elim (· ▸ one) (· ▸ two))
      simp only [List.length_cons,List.length_nil] at atLeast
      omega
    have cap := length_disjoint_bubbles (of_decide_eq_true nd) N
      (fun i _ => F.nodup.filter _) (fun i _ x hx => (List.mem_filter.mp hx).1) apart
    have lower := sum_le_pointwise A.labels (fun i => 9-packedDegree A.core i)
      (fun i => (N i).length) lower
    have demand : 31 < (A.labels.map (fun i => 9-packedDegree A.core i)).sum :=
      of_decide_eq_true total
    have size := F.size
    have nmax := h.orderUpper
    omega

end RamseyC11.CliqueProfiles
end

section
namespace RamseyC11.CliqueProfiles

open RamseyC9 K6EarCores

set_option maxRecDepth 4096

/-- The five attachment rows are sorted by the labels of the ear. -/
def attachmentRow (x : Nat) (i : Fin 5) : Nat :=
  bitWord 5 (fun j => packedGraph x (i.castAdd 5) (Fin.natAdd 5 j))

def sortedRows (x : Nat) : Prop :=
  ∀ i j : Fin 5, i.val < j.val → attachmentRow x i ≤ attachmentRow x j

def endsPresent (x : Nat) : Bool :=
  (List.finRange 5).any fun i => (List.finRange 5).any fun j =>
    decide (i ≠ j) && packedGraph x (i.castAdd 5 : Fin 10) 5 &&
      packedGraph x (j.castAdd 5 : Fin 10) 9

def retainedSixEarWords : List Nat :=
  [18726192686079,18726192702463,18726193210367,18728340169727,19275948508159,19275948516351]

theorem packedGraph_mono {a b : Nat} (inc : packedSubset a b) {i j : Fin m}
    (yes : packedGraph a i j=true) : packedGraph b i j=true := by
  obtain ⟨ne,ed⟩ := Bool.and_eq_true_iff.mp yes
  exact Bool.and_eq_true_iff.mpr ⟨ne,subset_bits.mp inc _ ed⟩

theorem attachmentRow_mono {a b : Nat} (inc : packedSubset a b) (i : Fin 5) :
    attachmentRow a i ≤ attachmentRow b i := by
  apply subset_le
  apply subset_bits.mpr
  intro k yes
  by_cases h : k<5
  · let j : Fin 5 := ⟨k,h⟩
    have test (x : Nat) : (attachmentRow x i).testBit k =
        packedGraph x (i.castAdd 5 : Fin 10) (Fin.natAdd 5 j) := bitWord_bit _ j
    rw [test] at yes ⊢
    exact packedGraph_mono inc yes
  · have bound : attachmentRow a i < 2^5 := bitWord_lt _
    have p : 2^5 ≤ 2^k := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound p)] at yes
    contradiction

theorem endsPresent_mono {a b : Nat} (inc : packedSubset a b) (yes : endsPresent a=true) :
    endsPresent b=true := by
  obtain ⟨i,hi,row⟩ := List.any_eq_true.mp yes
  obtain ⟨j,hj,test⟩ := List.any_eq_true.mp row
  obtain ⟨⟨ne,first⟩,last⟩ := Bool.and_eq_true_iff.mp test |>.imp Bool.and_eq_true_iff.mp id
  exact List.any_eq_true.mpr ⟨i,hi,List.any_eq_true.mpr
    ⟨j,hj,Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨ne,packedGraph_mono inc first⟩,packedGraph_mono inc last⟩⟩⟩

theorem packedDegree_mono {a b : Nat} (inc : packedSubset a b) (i : Fin m) :
    packedDegree a i ≤ packedDegree b i :=
  countP_mono (fun _ _ yes => packedGraph_mono inc yes)

theorem packedEdges_mono {a b : Nat} (inc : packedSubset a b) (m : Nat) :
    packedEdges m a ≤ packedEdges m b :=
  countP_mono (fun _ _ yes => packedGraph_mono inc yes)

private def impossibleOrder (lo hi : Nat) : Bool :=
  (List.finRange 5).any fun i => (List.finRange 5).any fun j =>
    decide (i.val<j.val ∧ attachmentRow hi j < attachmentRow lo i)

private def cliqueLabels (mask : Nat) : List (Fin 10) := marked mask

def recordedSixClique (lo mask : Nat) : Bool :=
  decide ((cliqueLabels mask).length=6) &&
    (cliqueLabels mask).all (fun i => (cliqueLabels mask).all (fun j =>
      (i==j) || packedGraph lo i j))

theorem recordedSixClique_sound {G : Graph n} {f : Fin 10→Fin n} (F : AttachmentFrame f)
    {lo mask : Nat} (record : recordedSixClique lo mask=true)
    (keep : ∀ i j, packedGraph lo i j=true → G.Adj (f i) (f j)) : G.ContainsClique 6 := by
  obtain ⟨len,pairs⟩ := Bool.and_eq_true_iff.mp record
  have size : (cliqueLabels mask).length=6 := of_decide_eq_true len
  have nd : (cliqueLabels mask).Nodup := by
    unfold cliqueLabels marked
    exact (List.nodup_finRange 10).filter _
  let id (i : Fin 6) := inList (cliqueLabels mask) (i.cast size.symm)
  have inject : Function.Injective id := fun i j eq =>
    Fin.ext (congrArg (fun t : Fin (cliqueLabels mask).length => t.val) (inList_injective _ nd eq))
  refine ⟨f ∘ id,fun _ _ eq => inject (F.injective eq),fun i j ne => ?_⟩
  have hi : id i ∈ cliqueLabels mask := inList_mem _ _
  have hj : id j ∈ cliqueLabels mask := inList_mem _ _
  have test := List.all_eq_true.mp (List.all_eq_true.mp pairs _ hi) _ hj
  exact keep _ _ ((Bool.or_eq_true_iff.mp test).resolve_left (fun eq => ne (inject (eq_of_beq eq))))

/-- Leaf checks use the packed incidence masks to avoid rebuilding
the ten lists of possible neighbours. -/
def fastEdgesTen (code : Nat) : Nat :=
  (List.range 45).countP code.testBit

theorem fastEdgesTen_exact (code : Nat) : fastEdgesTen code = packedEdges 10 code := by
  unfold fastEdgesTen packedEdges
  have perm : ((edgePairs 10).map (fun p => pairBit p.1 p.2)).Perm (List.range 45) := by decide +kernel
  rw [← perm.countP_eq,List.countP_map]
  apply List.countP_congr
  intro p h
  have ne : p.1≠p.2 := fun eq => (Fin.ne_of_lt (edgePairs_lt_of_mem h)) eq
  simp [Function.comp_apply,packedGraph,ne]

def incidentMaskTen (i : Fin 10) : Nat :=
  (#[ 68990043211, 137980086421, 275960172838, 551920345656, 1103840691136, 2207681379328, 4415362662400, 8830719098880, 17660637085696, 35115652612096] : Array Nat)[i.val]!

def degreeUnderNine (code : Nat) (i : Fin 10) : Bool :=
  code &&& incidentMaskTen i != incidentMaskTen i

theorem degreeUnderNine_sound {code : Nat} {i : Fin 10}
    (small : degreeUnderNine code i = true) : packedDegree code i ≤ 8 := by
  apply Classical.byContradiction
  intro h
  have all (j : Fin 10) (different : i≠j) : packedGraph code i j=true := by
    cases good : packedGraph code i j
    · exfalso
      have counter : ∀ i j : Fin 10, i≠j →
          (List.finRange 10).countP (fun x => decide (x≠i ∧ x≠j)) ≤ 8 := by decide +kernel
      have upper : packedDegree code i ≤
          (List.finRange 10).countP (fun x => decide (x≠i ∧ x≠j)) := countP_mono (fun v _ ok => by
        have ne1 := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
        apply decide_eq_true
        refine ⟨ne1.symm,?_⟩
        intro e
        subst v
        rw [good] at ok
        contradiction)
      exact h (Nat.le_trans upper (counter i j different))
    · rfl
  have maskBound : ∀ i : Fin 10, incidentMaskTen i < 2^45 := by decide +kernel
  have eq : packedSubset (incidentMaskTen i) code := by
    apply subset_bits.mpr
    intro k yes
    by_cases h : k<45
    · have incident : ∀ (i : Fin 10) (k : Fin 45), (incidentMaskTen i).testBit k.val = true →
          ∃ j : Fin 10, i≠j ∧ pairBit i j=k.val := by decide +kernel
      obtain ⟨j,ne,loc⟩ := incident i ⟨k,h⟩ yes
      change pairBit i j=k at loc
      rw [← loc]
      exact (Bool.and_eq_true_iff.mp (all j ne)).2
    · have pow : 2^45 ≤ 2^k := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (maskBound i) pow)] at yes
      contradiction
  unfold degreeUnderNine at small
  rw [Nat.and_comm,eq] at small
  simp at small

structure SixEarBoxWitness where
  report : Rejection 10
  edges : Nat
  validPaths : report.paths.checked report.core=true
  validBudget : report.budget edges=true

private def SixEarBoxWitness.covers (s : SixEarBoxWitness) (lo hi : Nat) : Bool :=
  (s.report.core &&& lo == s.report.core) &&
    s.report.selected.all (degreeUnderNine hi) &&
    (s.report.kind == 2 || decide (fastEdgesTen hi ≤ s.edges))

private theorem SixEarBoxWitness.rejects (s : SixEarBoxWitness)
    {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x lo hi : Nat}
    (withinL : packedSubset lo x) (withinH : packedSubset x hi)
    (correct : ∀ i j, packedGraph x i j=true ↔ G.Adj (f i) (f j))
    (yes : s.covers lo hi=true) : False := by
  obtain ⟨⟨incl,deg⟩,bound⟩ := Bool.and_eq_true_iff.mp yes |>.imp Bool.and_eq_true_iff.mp id
  have keep : ∀ i j, packedGraph s.report.core i j=true → G.Adj (f i) (f j) :=
    fun i j row => (correct i j).mp (packedGraph_mono withinL (packedGraph_mono (eq_of_beq incl) row))
  obtain ⟨edges,degs⟩ := packed_edge_degree_eq correct
  have degree (i : Fin 10) (hi : i∈s.report.selected) : G.degreeIn (labelList f) (f i)≤8 :=
    degs i ▸ Nat.le_trans (packedDegree_mono withinH i) (degreeUnderNine_sound (List.all_eq_true.mp deg i hi))
  rcases Bool.or_eq_true_iff.mp bound with onlyDegree | e
  · have alternate : s.report.budget (packedEdges 10 x)=true := by
      have kind := eq_of_beq onlyDegree
      have verified := s.validBudget
      unfold Rejection.budget Rejection.budgetFor at verified ⊢
      simpa only [kind,Nat.reduceEqDiff,ite_false,ite_true] using verified
    exact s.report.excluded h F (by decide) keep s.validPaths (by rw [edges]; exact Nat.le_refl _)
      degree alternate
  · exact s.report.excluded h F (by decide) keep s.validPaths
      (edges ▸ Nat.le_trans (packedEdges_mono withinH 10) (fastEdgesTen_exact hi ▸ of_decide_eq_true e))
      degree s.validBudget

private def leafChecked (seeds : Array SixEarBoxWitness) (lo hi tag : Nat) : Bool :=
  if tag=45 then impossibleOrder lo hi
  else if tag=46 then !endsPresent hi
  else if tag=47 then lo == hi && retainedSixEarWords.contains lo
  else if tag<1072 then recordedSixClique lo (tag-48)
  else match seeds[tag-1072]? with
    | none => false
    | some s => s.covers lo hi

private theorem leafChecked_sound (seeds : Array SixEarBoxWitness)
    {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10→Fin n} (F : AttachmentFrame f) {x lo hi tag : Nat}
    (loX : packedSubset lo x) (xHi : packedSubset x hi)
    (correct : ∀ i j, packedGraph x i j=true ↔ G.Adj (f i) (f j))
    (sorted : sortedRows x) (present : endsPresent x=true)
    (yes : leafChecked seeds lo hi tag=true) : x∈retainedSixEarWords := by
  unfold leafChecked at yes
  split at yes
  · obtain ⟨i,_,other⟩ := List.any_eq_true.mp yes
    obtain ⟨j,_,bad⟩ := List.any_eq_true.mp other
    obtain ⟨order,impossible⟩ : i.val<j.val ∧ attachmentRow hi j<attachmentRow lo i :=
      of_decide_eq_true bad
    have lower := attachmentRow_mono loX i
    have upper := attachmentRow_mono xHi j
    have sorted := sorted i j order
    omega
  split at yes
  · exact False.elim (Bool.noConfusion (yes.symm.trans
      (congrArg Bool.not (endsPresent_mono xHi present))))
  split at yes
  · obtain ⟨eq,mem⟩ := Bool.and_eq_true_iff.mp yes
    have same : x=lo := Nat.le_antisymm (eq_of_beq eq ▸ subset_le xHi) (subset_le loX)
    rw [same]
    simpa using mem
  split at yes
  · exact False.elim (h.no_six_clique (recordedSixClique_sound F yes
      (fun i j edge => (correct i j).mp (packedGraph_mono loX edge))))
  split at yes
  · contradiction
  · rename_i s _
    exact (s.rejects h F loX xHi correct yes).elim

private def unpackBoxTags (words : Array Nat) : List Nat :=
  words.toList.flatMap (fun word => (List.range 16).map (fun i => (word >>> (11*i))%2048))

private def checkBoxTree (seeds : Array SixEarBoxWitness) :
    Nat → Nat → Nat → List Nat → Option (List Nat)
  | 0,_,_,_ => none
  | _,_,_,[] => none
  | fuel+1,lo,hi,tag::rest =>
    if tag<45 then
      (checkBoxTree seeds fuel lo (hi ^^^ 2^tag) rest).bind (fun next =>
        checkBoxTree seeds fuel (lo ||| 2^tag) hi next)
    else if leafChecked seeds lo hi tag then some rest else none

def sixEarCoverage (seeds : Array SixEarBoxWitness) (code : Array Nat) (lo hi : Nat) : Bool :=
  (checkBoxTree seeds 32 lo hi (unpackBoxTags code)).isSome

theorem sixEarCoverage_sound (seeds : Array SixEarBoxWitness) (code : Array Nat) {lo hi : Nat}
    (coverage : sixEarCoverage seeds code lo hi=true)
    {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10→Fin n} (F : AttachmentFrame f) {x : Nat}
    (loX : packedSubset lo x) (xHi : packedSubset x hi)
    (correct : ∀ i j, packedGraph x i j=true ↔ G.Adj (f i) (f j))
    (sorted : sortedRows x) (present : endsPresent x=true) : x∈retainedSixEarWords := by
  have walk {fuel lo hi : Nat} {tags final : List Nat}
      (yes : checkBoxTree seeds fuel lo hi tags=some final)
      (lower : packedSubset lo x) (upper : packedSubset x hi) : x∈retainedSixEarWords := by
    induction fuel generalizing lo hi tags final with
    | zero => simp [checkBoxTree] at yes
    | succ fuel ih =>
      cases tags with
      | nil => simp [checkBoxTree] at yes
      | cons tag rest =>
        simp only [checkBoxTree] at yes
        split at yes
        · cases left : checkBoxTree seeds fuel lo (hi ^^^ 2^tag) rest with
          | none => simp [left] at yes
          | some k =>
            rcases regionSplit lower upper tag with a|b
            · exact ih left lower a
            · exact ih (by simpa [left] using yes) b upper
        · split at yes
          · rename_i really
            exact leafChecked_sound seeds h F lower upper correct sorted present really
          · contradiction
  unfold sixEarCoverage at coverage
  cases returns : checkBoxTree seeds 32 lo hi (unpackBoxTags code) with
  | none => simp [returns] at coverage
  | some k => exact walk returns loX xHi


def sixEarFloor : Nat := 17626681050111
def sixEarCeiling : Nat := 2^45-1

theorem encoded_six_ear {G : Graph n} {c : Fin 5 → Fin n}
    (A : AttachmentFrame c) (clique : ∀ i j, i≠j → G.Adj (c i) (c j))
    (ear : A.HasEarPath G 4) :
    ∃ (f : Fin 10→Fin n) (F : AttachmentFrame f) (code : Nat),
      packedSubset sixEarFloor code ∧ packedSubset code sixEarCeiling ∧
      (∀ i j, packedGraph code i j=true ↔ G.Adj (f i) (f j)) ∧
      sortedRows code ∧ endsPresent code=true := by
  classical
  obtain ⟨x,y,a,b,ne,xa,yb,P,loc⟩ := ear
  let row (i : Fin 5) := bitWord 5 (fun j => decide (G.Adj (c i) (P.vertex j)))
  let le (i j : Fin 5) := decide (row i≤row j)
  let sorted := (List.finRange 5).mergeSort le
  have perm := List.mergeSort_perm (List.finRange 5) le
  have len : sorted.length=5 := perm.length_eq.trans List.length_finRange
  have nd : sorted.Nodup := perm.nodup_iff.mpr (List.nodup_finRange 5)
  let idx (i : Fin 5) := inList sorted (i.cast len.symm)
  have injIdx : Function.Injective idx := fun i j e =>
    Fin.ext (congrArg (fun t : Fin sorted.length => t.val) (inList_injective _ nd e))
  let f : Fin 10 → Fin n := glueLabels (c ∘ idx) P.vertex
  have fresh (v : Fin 5) (u : Fin 5) : P.vertex v≠c (idx u) := A.fresh _ (loc v) _
  have inject : Function.Injective f := by
    intro i j same
    change Fin (5+5) at i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [f,glueLabels,Fin.addCases_left,Fin.addCases_right,Function.comp_apply] at same
    · exact congrArg _ (injIdx (A.injective same))
    · exact (fresh _ _ same.symm).elim
    · exact (fresh _ _ same).elim
    · exact congrArg _ (P.injective same)
  obtain ⟨F⟩ := exists_attachmentFrame f inject
  let edge (i j : Fin 10) := decide (G.Adj (f i) (f j))
  let code := graphWord 10 edge
  have encode (i j : Fin 10) : packedGraph code i j=edge i j :=
    graphWord_correct edge (fun i j => Bool.eq_iff_iff.mpr
      ⟨fun e => decide_eq_true (G.symmetric (of_decide_eq_true e)),
        fun e => decide_eq_true (G.symmetric (of_decide_eq_true e))⟩)
      (fun i => decide_eq_false (G.loopless _)) (by decide) i j
  have correct (i j : Fin 10) : packedGraph code i j=true ↔ G.Adj (f i) (f j) := by
    rw [encode]
    exact ⟨of_decide_eq_true,decide_eq_true⟩
  have full (i j : Fin 10) (smallI : i.val<5) (smallJ : j.val<5) (diff : i≠j) :
      G.Adj (f i) (f j) := by
    let u : Fin 5 := ⟨i.val,smallI⟩
    let v : Fin 5 := ⟨j.val,smallJ⟩
    have eu : u.castAdd 5 = i := Fin.ext rfl
    have ev : v.castAdd 5 = j := Fin.ext rfl
    rw [← eu,← ev]
    simp only [f,glueLabels,Fin.addCases_left,Function.comp_apply]
    exact clique _ _ (fun eq => diff (eu.symm.trans ((congrArg (Fin.castAdd 5) (injIdx eq)).trans ev)))
  have consecutive (k : Fin 4) :
      G.Adj (f (Fin.natAdd 5 k.castSucc)) (f (Fin.natAdd 5 k.succ)) := by
    simpa only [f,glueLabels,Fin.addCases_right] using P.consecutive k
  have required (k : Fin 45) (yes : sixEarFloor.testBit k.val=true) :
      ∃ (i j : Fin 10), i≠j ∧ pairBit i j=k.val ∧ (
      (i.val<5 ∧ j.val<5) ∨ ∃ p : Fin 4, i=Fin.natAdd 5 p.castSucc ∧ j=Fin.natAdd 5 p.succ) := by
    exact (show ∀ k : Fin 45, sixEarFloor.testBit k.val=true →
      ∃ (i j : Fin 10), i≠j ∧ pairBit i j=k.val ∧ (
      (i.val<5 ∧ j.val<5) ∨ ∃ p : Fin 4, i=Fin.natAdd 5 p.castSucc ∧ j=Fin.natAdd 5 p.succ)
      by decide +kernel) k yes
  have lower : packedSubset sixEarFloor code := by
    apply subset_bits.mpr
    intro k bit
    by_cases small : k<45
    · obtain ⟨i,j,diff,eq,needed⟩ := required ⟨k,small⟩ bit
      change pairBit i j = k at eq
      rw [← eq]
      have near : G.Adj (f i) (f j) := by
        rcases needed with ⟨i,j⟩|⟨p,rfl,rfl⟩
        · exact full _ _ i j diff
        · exact consecutive p
      exact (Bool.and_eq_true_iff.mp ((correct i j).mpr near)).2
    · have pow : sixEarFloor < 2^45 := by decide
      have le : 2^45 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le pow le)] at bit
      contradiction
  have bound : code < 2^45 := by
    unfold code graphWord
    exact bitWord_lt _
  have sortedAt : sorted.Pairwise (fun i j => row i≤row j) := by
    simpa [le] using
      (List.pairwise_mergeSort (le:=le)
        (by intro i j k a b; simpa [le] using Nat.le_trans (of_decide_eq_true a) (of_decide_eq_true b))
        (by intro i j; rcases Nat.le_total (row i) (row j) with h|h <;> simp [le,h])
        (List.finRange 5))
  have rowEq (i : Fin 5) : attachmentRow code i = row (idx i) := by
    unfold attachmentRow row
    congr 1
    funext j
    simpa only [edge,f,glueLabels,Fin.addCases_left,Fin.addCases_right,Function.comp_apply] using
      encode (i.castAdd 5) (Fin.natAdd 5 j)
  have sortedCode : sortedRows code := by
    intro i j lo
    rw [rowEq,rowEq]
    exact List.pairwise_iff_getElem.mp sortedAt i.val j.val (by simpa [len] using i.isLt)
      (by simpa [len] using j.isLt) lo
  have onto (i : Fin 5) : ∃ j, idx j=i := by
    obtain ⟨k,within,heq⟩ := List.mem_iff_getElem.mp (perm.mem_iff.mpr (List.mem_finRange i))
    exact ⟨⟨k,len ▸ within⟩,heq⟩
  obtain ⟨i,ei⟩ := onto a
  obtain ⟨j,ej⟩ := onto b
  have diff : i≠j := fun e => ne (ei.symm.trans ((congrArg idx e).trans ej))
  have atA : G.Adj (f (i.castAdd 5 : Fin 10)) (f 5) := by
    rw [show (5 : Fin 10) = Fin.natAdd 5 (0 : Fin 5) from rfl]
    simp only [f,glueLabels,Fin.addCases_left,Fin.addCases_right,Function.comp_apply]
    rw [ei]
    exact P.first.symm ▸ G.symmetric xa
  have atB : G.Adj (f (j.castAdd 5 : Fin 10)) (f 9) := by
    rw [show (9 : Fin 10) = Fin.natAdd 5 (4 : Fin 5) from rfl]
    simp only [f,glueLabels,Fin.addCases_left,Fin.addCases_right,Function.comp_apply]
    rw [ej]
    exact P.last.symm ▸ G.symmetric yb
  refine ⟨f,F,code,lower,Nat.and_two_pow_sub_one_of_lt_two_pow bound,correct,sortedCode,?_⟩
  exact List.any_eq_true.mpr ⟨i,List.mem_finRange _,List.any_eq_true.mpr
    ⟨j,List.mem_finRange _,by simp [decide_eq_true diff,(correct _ _).mpr atA,(correct _ _).mpr atB]⟩⟩

end RamseyC11.CliqueProfiles
end

section
namespace RamseyC11.CliqueProfiles
open RamseyC9 SixEarExtension K6EarCores

set_option maxRecDepth 4096

/-- Positive witnesses for a length-six ear in the core augmented by
a path of length at most two. Its endpoints carry the indicated labels. -/
structure EarTable (m : Nat) where
  words : Array Nat

def EarTable.word {m : Nat} (T : EarTable m) (d : Nat) (i j : Fin m) : Nat :=
  T.words[d*(m*m)+m*i.val+j.val]?.getD 0

def EarTable.has {m : Nat} (T : EarTable m) (d : Nat) (i j : Fin m) : Bool :=
  T.word d i j != 0

def EarTable.checked {m : Nat} (wide : 5≤m) (T : EarTable m) (core : Nat) : Bool :=
  [0,1,2].all (fun d => (List.finRange m).all fun i => (List.finRange m).all fun j =>
    (T.word d i j == 0) ||
    checkedEarWordFor (k:=5) (by omega : 5≤m+(d+1)) 4 4
      (extendedEdgesFor (packedGraph core) d [i] [j]) (T.word d i j))

theorem EarTable.no_link {G : Graph n} {m : Nat} (wide : 5≤m) {f : Fin m → Fin n}
    (F : AttachmentFrame f) {T : EarTable m} {core : Nat}
    (keep : ∀ i j, packedGraph core i j = true → G.Adj (f i) (f j))
    (check : T.checked wide core=true)
    (absent : NoEarAtLengths G (fun i : Fin 5 => f (i.castLE wide)) 4 4)
    {x y : Fin n} {d : Nat} (small : d≤2) (outside : G.HasPathIn d x y F.out)
    {i j : Fin m} (xi : G.Adj x (f i)) (yj : G.Adj y (f j))
    (link : T.has d i j=true) : False := by
  have eligible : d ∈ [0,1,2] := by
    rcases (show d=0 ∨ d=1 ∨ d=2 by omega) with rfl|rfl|rfl <;> decide
  have word := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check d eligible)
    i (List.mem_finRange _)) j (List.mem_finRange _)
  have yes := (Bool.or_eq_true_iff.mp word).resolve_left (fun zero => by
    simp only [EarTable.has, eq_of_beq zero, bne_self_eq_false, Bool.false_eq_true] at link)
  obtain ⟨P,stay⟩ := outside
  have adj := extendLabel_preserveFor P (packedGraph core) keep [i] [j]
    (fun z hz => (List.mem_singleton.mp hz).symm ▸ xi)
    (fun z hz => (List.mem_singleton.mp hz).symm ▸ yj)
  have limit : 5≤m+(d+1) := by omega
  apply checkedEarWordFor_sound limit 4 4 (extendLabelFor f P)
    (extendLabel_injectiveFor F P stay) _ adj _ yes
  have left (k : Fin 5) :
      k.castLE limit = (k.castLE wide).castAdd (d+1) := Fin.ext rfl
  simpa only [left,extendLabelFor,Fin.addCases_left] using absent

def combinedBlocked {m : Nat} (cycles : PathTable m) (ears : EarTable m)
    (d : Nat) (i j : Fin m) : Bool :=
  cycles.has (9-d) j i || ears.has d i j

def combinedRules {m : Nat} (cycles : PathTable m) (ears : EarTable m) : ProfileRules m where
  allowed := compatibleSubsets (fun i j => !combinedBlocked cycles ears 0 i j) (List.finRange m)
  blocked P Q d := P.any (fun i => Q.any (fun j => combinedBlocked cycles ears d i j))

theorem combinedRules_sound {G : Graph n} {m : Nat} (wide : 5≤m) {f : Fin m→Fin n}
    (F : AttachmentFrame f) {cycles : PathTable m} {ears : EarTable m} {core : Nat}
    (keep : ∀ i j, packedGraph core i j = true → G.Adj (f i) (f j))
    (cyclesOK : cycles.checked core=true) (earsOK : ears.checked wide core=true)
    (avoid : ¬ ContainsC11 G) (absent : NoEarAtLengths G (fun i : Fin 5 => f (i.castLE wide)) 4 4) :
    ProfileSound (G:=G) F (combinedRules cycles ears) := by
  classical
  have forbidden {x y : Fin n} {d : Nat} {i j : Fin m} (small : d≤2)
      (outside : G.HasPathIn d x y F.out) (xi : G.Adj x (f i)) (yj : G.Adj y (f j))
      (yes : combinedBlocked cycles ears d i j=true) : False :=
    (Bool.or_eq_true_iff.mp yes).elim
      (cycles.no_link F keep cyclesOK avoid small outside xi yj)
      (ears.no_link wide F keep earsOK absent small outside xi yj)
  have forbids {x y : Fin n} {d : Nat} (small : d≤2) (outside : G.HasPathIn d x y F.out)
      (P Q : Profile m) (first : ∀ i∈P, G.Adj x (f i)) (last : ∀ j∈Q, G.Adj y (f j))
      (yes : (combinedRules cycles ears).blocked P Q d=true) : False := by
    obtain ⟨i,hi,test⟩ := List.any_eq_true.mp yes
    obtain ⟨j,hj,link⟩ := List.any_eq_true.mp test
    exact forbidden small outside (first i hi) (last j hj) link
  refine ⟨?_,?_,?_⟩
  · intro x hx
    apply filter_mem_compatibleSubsets
    intro i _ j _ ei ej
    cases h : combinedBlocked cycles ears 0 i j
    · rfl
    · exact (forbidden (d:=0) (by decide) ⟨Graph.SimplePath.single G x,fun _ => hx⟩
        (of_decide_eq_true ei) (of_decide_eq_true ej) h).elim
  · intro x y d small path yes
    exact forbids small path _ _ (fun i hi => (externalProfile_mem f x i).mp hi)
      (fun j hj => (externalProfile_mem f y j).mp hj) yes
  · intro x y d P Q small path first last yes
    exact forbids small path P Q first last yes


structure ShortBoxWitness where
  report : Rejection 10
  ears : EarTable 10
  edges : Nat
  validPaths : report.paths.checked report.core=true
  validEars : ears.checked (by decide) report.core=true
  validBudget : report.budgetFor (combinedRules report.paths ears) edges=true

def ShortBoxWitness.covers (s : ShortBoxWitness) (lo hi : Nat) : Bool :=
  (s.report.core &&& lo == s.report.core) &&
    s.report.selected.all (fun i => decide (packedDegree hi i≤8)) &&
    (s.report.kind == 2 || decide (packedEdges 10 hi ≤ s.edges))

def ShortBoxWitness.coversFast (s : ShortBoxWitness) (lo hi : Nat) : Bool :=
  (s.report.core &&& lo == s.report.core) &&
    s.report.selected.all (degreeUnderNine hi) &&
    (s.report.kind == 2 || decide (fastEdgesTen hi ≤ s.edges))

theorem ShortBoxWitness.coversFast_sound (s : ShortBoxWitness) (lo hi : Nat)
    (h : s.coversFast lo hi=true) : s.covers lo hi=true := by
  obtain ⟨⟨keep,degrees⟩,cap⟩ := Bool.and_eq_true_iff.mp h |>.imp Bool.and_eq_true_iff.mp id
  change (_ && _ && _)=true
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨keep,?_⟩,?_⟩
  · exact List.all_eq_true.mpr (fun i hi => decide_eq_true
      (degreeUnderNine_sound (List.all_eq_true.mp degrees i hi)))
  · simpa only [fastEdgesTen_exact] using cap

theorem ShortBoxWitness.rejects (s : ShortBoxWitness)
    {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x lo hi : Nat}
    (withinL : packedSubset lo x) (withinH : packedSubset x hi)
    (correct : ∀ i j, packedGraph x i j=true ↔ G.Adj (f i) (f j))
    (absent : NoEarAtLengths G (fun i : Fin 5 => f (i.castAdd 5)) 4 4)
    (yes : s.covers lo hi=true) : False := by
  obtain ⟨⟨incl,deg⟩,bound⟩ := Bool.and_eq_true_iff.mp yes |>.imp Bool.and_eq_true_iff.mp id
  have keep : ∀ i j, packedGraph s.report.core i j=true → G.Adj (f i) (f j) :=
    fun i j row => (correct i j).mp (packedGraph_mono withinL (packedGraph_mono (eq_of_beq incl) row))
  obtain ⟨edges,degs⟩ := packed_edge_degree_eq correct
  have degree (i : Fin 10) (hi : i∈s.report.selected) : G.degreeIn (labelList f) (f i)≤8 :=
    degs i ▸ Nat.le_trans (packedDegree_mono withinH i) (of_decide_eq_true (List.all_eq_true.mp deg i hi))
  have rules := combinedRules_sound (by decide) F keep s.validPaths s.validEars h.restrictions.noCycle absent
  rcases Bool.or_eq_true_iff.mp bound with onlyDegree | e
  · have alternate : s.report.budgetFor (combinedRules s.report.paths s.ears) (packedEdges 10 x)=true := by
      have kind := eq_of_beq onlyDegree
      have verified := s.validBudget
      unfold Rejection.budgetFor at verified ⊢
      simpa only [kind,Nat.reduceEqDiff,ite_false,ite_true] using verified
    exact s.report.excludedUsing h F (by decide) rules (by rw [edges]; exact Nat.le_refl _)
      degree alternate
  · exact s.report.excludedUsing h F (by decide) rules
      (edges ▸ Nat.le_trans (packedEdges_mono withinH 10) (of_decide_eq_true e))
      degree s.validBudget


def shortAttachmentRow (code : Nat) (i : Fin 5) : Nat :=
  attachmentRow code i % 16

def shortSortedRows (code : Nat) : Prop :=
  ∀ i j : Fin 5, i.val<j.val → shortAttachmentRow code i≤shortAttachmentRow code j

def shortEndsPresent (code : Nat) : Bool :=
  (List.finRange 5).any fun i => (List.finRange 5).any fun j =>
    decide (i≠j) && packedGraph code (i.castAdd 5 : Fin 10) 5 &&
      packedGraph code (j.castAdd 5 : Fin 10) 8

def fiveEarFloor : Nat := 4432541516799

private theorem shortAttachmentRow_mono {a b : Nat} (inc : packedSubset a b) (i : Fin 5) :
    shortAttachmentRow a i ≤ shortAttachmentRow b i := by
  apply subset_le
  apply subset_bits.mpr
  intro k bit
  have p (x : Nat) : (shortAttachmentRow x i).testBit k =
      (decide (k < 4) && (attachmentRow x i).testBit k) := by
    unfold shortAttachmentRow
    exact Nat.testBit_mod_two_pow _ 4 k
  rw [p] at bit ⊢
  obtain ⟨small,rest⟩ := Bool.and_eq_true_iff.mp bit
  let j : Fin 5 := ⟨k,by have h := of_decide_eq_true small; omega⟩
  have test (x : Nat) : (attachmentRow x i).testBit k =
      packedGraph x (i.castAdd 5 : Fin 10) (Fin.natAdd 5 j) := bitWord_bit _ j
  rw [test] at rest ⊢
  exact Bool.and_eq_true_iff.mpr ⟨small,packedGraph_mono inc rest⟩

private theorem shortEndsPresent_mono {a b : Nat} (inc : packedSubset a b) (yes : shortEndsPresent a=true) :
    shortEndsPresent b=true := by
  obtain ⟨i,hi,row⟩ := List.any_eq_true.mp yes
  obtain ⟨j,hj,test⟩ := List.any_eq_true.mp row
  obtain ⟨⟨ne,first⟩,last⟩ := Bool.and_eq_true_iff.mp test |>.imp Bool.and_eq_true_iff.mp id
  exact List.any_eq_true.mpr ⟨i,hi,List.any_eq_true.mpr
    ⟨j,hj,Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨ne,packedGraph_mono inc first⟩,packedGraph_mono inc last⟩⟩⟩

structure FiveEarCensus where
  seeds : Array ShortBoxWitness
  ears : Array Nat
  remaining : List Nat
  tree : Array Nat

private def shortLeaf (M : FiveEarCensus) (lo hi tag : Nat) : Bool :=
  if tag=45 then (List.finRange 5).any fun i => (List.finRange 5).any fun j =>
    decide (i.val<j.val ∧ shortAttachmentRow hi j < shortAttachmentRow lo i)
  else if tag=46 then !shortEndsPresent hi
  else if tag=47 then lo == hi && M.remaining.contains lo
  else if tag<1072 then recordedSixClique lo (tag-48)
  else if tag<2048 then match M.seeds[tag-1072]? with
    | none => false
    | some s => s.coversFast lo hi
  else match M.ears[tag-2048]? with
    | none => false
    | some word => checkedEarWordFor (k:=5) (by decide : 5≤10) 4 4 (packedGraph lo) word

private theorem shortLeaf_sound (M : FiveEarCensus)
    {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10→Fin n} (F : AttachmentFrame f) {x lo hi tag : Nat}
    (loX : packedSubset lo x) (xHi : packedSubset x hi)
    (correct : ∀ i j, packedGraph x i j=true ↔ G.Adj (f i) (f j))
    (sorted : shortSortedRows x) (present : shortEndsPresent x=true)
    (absent : NoEarAtLengths G (fun i : Fin 5 => f (i.castAdd 5)) 4 4)
    (yes : shortLeaf M lo hi tag=true) : x∈M.remaining := by
  have lower : ∀ i j, packedGraph lo i j=true → G.Adj (f i) (f j) :=
    fun i j a => (correct i j).mp (packedGraph_mono loX a)
  unfold shortLeaf at yes
  split at yes
  · obtain ⟨i,_,other⟩ := List.any_eq_true.mp yes
    obtain ⟨j,_,bad⟩ := List.any_eq_true.mp other
    obtain ⟨order,impossible⟩ : i.val<j.val ∧ shortAttachmentRow hi j<shortAttachmentRow lo i :=
      of_decide_eq_true bad
    have lower := shortAttachmentRow_mono loX i
    have upper := shortAttachmentRow_mono xHi j
    have sorted := sorted i j order
    omega
  split at yes
  · exact False.elim (Bool.noConfusion (yes.symm.trans
      (congrArg Bool.not (shortEndsPresent_mono xHi present))))
  split at yes
  · obtain ⟨eq,mem⟩ := Bool.and_eq_true_iff.mp yes
    have same : x=lo := Nat.le_antisymm (eq_of_beq eq ▸ subset_le xHi) (subset_le loX)
    rw [same]
    simpa using mem
  split at yes
  · exact False.elim (h.no_six_clique (recordedSixClique_sound F yes lower))
  split at yes
  · split at yes
    · contradiction
    · rename_i s _
      exact (s.rejects h F loX xHi correct absent (s.coversFast_sound _ _ yes)).elim
  · split at yes
    · contradiction
    · exact (checkedEarWordFor_sound (by decide : 5≤10) 4 4 f F.injective
        (packedGraph lo) lower absent yes).elim

private def unpackShortTags (words : Array Nat) : List Nat :=
  words.toList.flatMap (fun word => (List.range 16).map (fun i => (word >>> (12*i))%4096))

private def shortTree (M : FiveEarCensus) : Nat → Nat → Nat → List Nat → Option (List Nat)
  | 0,_,_,_ => none
  | _,_,_,[] => none
  | fuel+1,lo,hi,tag::rest =>
    if tag<45 then
      (shortTree M fuel lo (hi ^^^ 2^tag) rest).bind (fun next =>
        shortTree M fuel (lo ||| 2^tag) hi next)
    else if shortLeaf M lo hi tag then some rest else none

def fiveEarCoverage (M : FiveEarCensus) (lo hi : Nat) : Bool :=
  (shortTree M 32 lo hi (unpackShortTags M.tree)).isSome

theorem fiveEarCoverage_sound (M : FiveEarCensus) {lo hi : Nat}
    (coverage : fiveEarCoverage M lo hi=true)
    {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10→Fin n} (F : AttachmentFrame f) {x : Nat}
    (loX : packedSubset lo x) (xHi : packedSubset x hi)
    (correct : ∀ i j, packedGraph x i j=true ↔ G.Adj (f i) (f j))
    (sorted : shortSortedRows x) (present : shortEndsPresent x=true)
    (absent : NoEarAtLengths G (fun i : Fin 5 => f (i.castAdd 5)) 4 4) : x∈M.remaining := by
  have walk {fuel lo hi : Nat} {tags final : List Nat}
      (yes : shortTree M fuel lo hi tags=some final)
      (lower : packedSubset lo x) (upper : packedSubset x hi) : x∈M.remaining := by
    induction fuel generalizing lo hi tags final with
    | zero => simp [shortTree] at yes
    | succ fuel ih =>
      cases tags with
      | nil => simp [shortTree] at yes
      | cons tag rest =>
        simp only [shortTree] at yes
        split at yes
        · cases left : shortTree M fuel lo (hi ^^^ 2^tag) rest with
          | none => simp [left] at yes
          | some k =>
            rcases regionSplit lower upper tag with a|b
            · exact ih left lower a
            · exact ih (by simpa [left] using yes) b upper
        · split at yes
          · rename_i really
            exact shortLeaf_sound M h F lower upper correct sorted present absent really
          · contradiction
  unfold fiveEarCoverage at coverage
  cases returns : shortTree M 32 lo hi (unpackShortTags M.tree) with
  | none => simp [returns] at coverage
  | some k => exact walk returns loX xHi

theorem encoded_five_ear {G : Graph n} {c : Fin 5 → Fin n}
    (A : AttachmentFrame c) (clique : ∀ i j, i≠j → G.Adj (c i) (c j))
    (h : MinimalDensityCounterexample G)
    (ear : A.HasEarPath G 3) (absent : ¬ A.HasEarPath G 4) :
    ∃ (f : Fin 10→Fin n) (_F : AttachmentFrame f) (code : Nat),
      packedSubset fiveEarFloor code ∧ packedSubset code sixEarCeiling ∧
      (∀ i j, packedGraph code i j=true ↔ G.Adj (f i) (f j)) ∧
      shortSortedRows code ∧ shortEndsPresent code=true ∧
      NoEarAtLengths G (fun i : Fin 5 => f (i.castAdd 5)) 4 4 := by
  classical
  obtain ⟨x,y,a,b,ne,xa,yb,P,loc⟩ := ear
  let before := glueLabels c P.vertex
  have bIn := injection_on_extension A P.injective loc
  obtain ⟨B⟩ := exists_attachmentFrame before bIn
  have mid : P.vertex 1 = before (Fin.natAdd 5 (1 : Fin 4)) := by
    simp only [before,glueLabels,Fin.addCases_right]
  obtain ⟨w,hw,near⟩ := exists_label_neighbour B (minimum_degree_nine h)
    (i:=Fin.natAdd 5 (1 : Fin 4)) (by
      have mem : before (Fin.natAdd 5 (1 : Fin 4)) ∈ labelList before :=
        List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩
      simpa [labelList] using G.degreeIn_le_pred_length mem)
  let v : Fin 5→Fin n := Fin.lastCases w P.vertex
  have wOut : w∈A.out := frame_mem_of_fresh A (fun i eq =>
    B.fresh _ hw (i.castAdd 4) (by simpa only [before,glueLabels,Fin.addCases_left] using eq))
  have vOut (i : Fin 5) : v i∈A.out := by
    induction i using Fin.lastCases with
    | last => simpa only [v,Fin.lastCases_last] using wOut
    | cast i => simpa only [v,Fin.lastCases_castSucc] using loc i
  have vIn : Function.Injective v := injective_lastCases w P.injective (fun i eq =>
    B.fresh _ hw (Fin.natAdd 5 i) (by simpa only [before,glueLabels,Fin.addCases_right] using eq.symm))
  let row (i : Fin 5) := bitWord 5 (fun j => decide (G.Adj (c i) (v j))) % 16
  let le (i j : Fin 5) := decide (row i≤row j)
  let sorted := (List.finRange 5).mergeSort le
  have perm := List.mergeSort_perm (List.finRange 5) le
  have len : sorted.length=5 := perm.length_eq.trans List.length_finRange
  have nd : sorted.Nodup := perm.nodup_iff.mpr (List.nodup_finRange 5)
  let idx (i : Fin 5) := inList sorted (i.cast len.symm)
  have injIdx : Function.Injective idx := fun i j e =>
    Fin.ext (congrArg (fun t : Fin sorted.length => t.val) (inList_injective _ nd e))
  let f : Fin 10 → Fin n := glueLabels (c ∘ idx) v
  have fresh (j : Fin 5) (i : Fin 5) : v j≠c (idx i) := A.fresh _ (vOut j) _
  have inject : Function.Injective f := by
    intro i j same
    change Fin (5+5) at i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [f,glueLabels,Fin.addCases_left,Fin.addCases_right,Function.comp_apply] at same
    · exact congrArg _ (injIdx (A.injective same))
    · exact (fresh _ _ same.symm).elim
    · exact (fresh _ _ same).elim
    · exact congrArg _ (vIn same)
  obtain ⟨F⟩ := exists_attachmentFrame f inject
  let edge (i j : Fin 10) := decide (G.Adj (f i) (f j))
  let code := graphWord 10 edge
  have encode (i j : Fin 10) : packedGraph code i j=edge i j :=
    graphWord_correct edge (fun i j => Bool.eq_iff_iff.mpr
      ⟨fun e => decide_eq_true (G.symmetric (of_decide_eq_true e)),
        fun e => decide_eq_true (G.symmetric (of_decide_eq_true e))⟩)
      (fun i => decide_eq_false (G.loopless _)) (by decide) i j
  have correct (i j : Fin 10) : packedGraph code i j=true ↔ G.Adj (f i) (f j) := by
    rw [encode]
    exact ⟨of_decide_eq_true,decide_eq_true⟩
  have full (i j : Fin 10) (smallI : i.val<5) (smallJ : j.val<5) (diff : i≠j) :
      G.Adj (f i) (f j) := by
    let u : Fin 5 := ⟨i.val,smallI⟩
    let v : Fin 5 := ⟨j.val,smallJ⟩
    have eu : u.castAdd 5 = i := Fin.ext rfl
    have ev : v.castAdd 5 = j := Fin.ext rfl
    rw [← eu,← ev]
    simp only [f,glueLabels,Fin.addCases_left,Function.comp_apply]
    exact clique _ _ (fun eq => diff (eu.symm.trans ((congrArg (Fin.castAdd 5) (injIdx eq)).trans ev)))
  have consecutive (k : Fin 3) :
      G.Adj (f (Fin.natAdd 5 k.castSucc.castSucc)) (f (Fin.natAdd 5 k.succ.castSucc)) := by
    simpa only [f,glueLabels,Fin.addCases_right,v,Fin.lastCases_castSucc] using P.consecutive k
  have added : G.Adj (f 6) (f 9) := by
    rw [show (6 : Fin 10)=Fin.natAdd 5 ((1:Fin 4).castSucc) from rfl,
      show (9 : Fin 10)=Fin.natAdd 5 (Fin.last 4) from rfl]
    simp only [f,glueLabels,Fin.addCases_right,v,Fin.lastCases_castSucc,Fin.lastCases_last]
    exact G.symmetric (mid.symm ▸ near)
  have required (k : Fin 45) (yes : fiveEarFloor.testBit k.val=true) :
      ∃ (i j : Fin 10), i≠j ∧ pairBit i j=k.val ∧ (
      (i.val<5 ∧ j.val<5) ∨ (i=6 ∧ j=9) ∨
      ∃ p : Fin 3, i=Fin.natAdd 5 p.castSucc.castSucc ∧ j=Fin.natAdd 5 p.succ.castSucc) := by
    exact (show ∀ k : Fin 45, fiveEarFloor.testBit k.val=true →
      ∃ (i j : Fin 10), i≠j ∧ pairBit i j=k.val ∧ (
      (i.val<5 ∧ j.val<5) ∨ (i=6 ∧ j=9) ∨
      ∃ p : Fin 3, i=Fin.natAdd 5 p.castSucc.castSucc ∧ j=Fin.natAdd 5 p.succ.castSucc)
      by decide +kernel) k yes
  have lower : packedSubset fiveEarFloor code := by
    apply subset_bits.mpr
    intro k bit
    by_cases small : k<45
    · obtain ⟨i,j,diff,eq,needed⟩ := required ⟨k,small⟩ bit
      change pairBit i j = k at eq
      rw [← eq]
      have near : G.Adj (f i) (f j) := by
        rcases needed with ⟨i,j⟩|⟨rfl,rfl⟩|⟨p,rfl,rfl⟩
        · exact full _ _ i j diff
        · exact added
        · exact consecutive p
      exact (Bool.and_eq_true_iff.mp ((correct i j).mpr near)).2
    · have pow : fiveEarFloor < 2^45 := by decide
      have le : 2^45 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le pow le)] at bit
      contradiction
  have bound : code < 2^45 := by
    unfold code graphWord
    exact bitWord_lt _
  have sortedAt : sorted.Pairwise (fun i j => row i≤row j) := by
    simpa [le] using
      (List.pairwise_mergeSort (le:=le)
        (by intro i j k a b; simpa [le] using Nat.le_trans (of_decide_eq_true a) (of_decide_eq_true b))
        (by intro i j; rcases Nat.le_total (row i) (row j) with h|h <;> simp [le,h])
        (List.finRange 5))
  have rowEq (i : Fin 5) : shortAttachmentRow code i = row (idx i) := by
    unfold shortAttachmentRow attachmentRow row
    congr 2
    funext j
    simpa only [edge,f,glueLabels,Fin.addCases_left,Fin.addCases_right,Function.comp_apply] using
      encode (i.castAdd 5) (Fin.natAdd 5 j)
  have sortedCode : shortSortedRows code := by
    intro i j lo
    rw [rowEq,rowEq]
    exact List.pairwise_iff_getElem.mp sortedAt i.val j.val (by simpa [len] using i.isLt)
      (by simpa [len] using j.isLt) lo
  have onto (i : Fin 5) : ∃ j, idx j=i := by
    obtain ⟨k,within,heq⟩ := List.mem_iff_getElem.mp (perm.mem_iff.mpr (List.mem_finRange i))
    exact ⟨⟨k,len ▸ within⟩,heq⟩
  obtain ⟨i,ei⟩ := onto a
  obtain ⟨j,ej⟩ := onto b
  have diff : i≠j := fun e => ne (ei.symm.trans ((congrArg idx e).trans ej))
  have atA : G.Adj (f (i.castAdd 5 : Fin 10)) (f 5) := by
    rw [show (5 : Fin 10) = Fin.natAdd 5 (0 : Fin 5) from rfl]
    simp only [f,glueLabels,Fin.addCases_left,Fin.addCases_right,Function.comp_apply]
    rw [show (0 : Fin 5)=(0 : Fin 4).castSucc from rfl]
    simp only [v,Fin.lastCases_castSucc]
    rw [ei]
    exact P.first.symm ▸ G.symmetric xa
  have atB : G.Adj (f (j.castAdd 5 : Fin 10)) (f 8) := by
    rw [show (8 : Fin 10) = Fin.natAdd 5 ((Fin.last 3).castSucc) from rfl]
    simp only [f,glueLabels,Fin.addCases_left,Fin.addCases_right,Function.comp_apply]
    simp only [v,Fin.lastCases_castSucc]
    rw [ej]
    exact P.last.symm ▸ G.symmetric yb
  refine ⟨f,F,code,lower,Nat.and_two_pow_sub_one_of_lt_two_pow bound,correct,sortedCode,?_,?_⟩
  · exact List.any_eq_true.mpr ⟨i,List.mem_finRange _,List.any_eq_true.mpr
      ⟨j,List.mem_finRange _,by simp [decide_eq_true diff,(correct _ _).mpr atA,(correct _ _).mpr atB]⟩⟩

  · intro d lo hi u z i j ne nearI nearJ Q stay
    have N : NoEarAtLengths G c 4 4 := noEarAtLengths_of_forbidden A (fun k l u => by
      have eq : k=4 := by omega
      exact eq.symm ▸ absent)
    simp only [f,glueLabels,Fin.addCases_left,Function.comp_apply] at nearI nearJ stay
    exact N d lo hi (fun e => ne (injIdx e)) nearI nearJ Q (fun u j => by
      obtain ⟨i,eq⟩ := onto j
      exact eq ▸ stay u i)

end RamseyC11.CliqueProfiles
end

section
namespace RamseyC11.CliqueProfiles

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def group4_seed0 : ShortBoxWitness where
  report := ⟨107576566783, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 692991779890, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 692991779875, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 692334462820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 692333213845, 0, 0, 0, 0, 0, 0, 0, 0, 0, 692616271990,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 692616271975, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 692884629385, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10091979825, 14386947105, 18916922145, 24032723745, 27792851745, 31819383585, 0,
  40926204705, 0, 0, 0, 14386947090, 18916922130, 24032723730, 27792851730, 31819383570, 0, 40926204690, 43311981618,
  0, 0, 0, 18916921875, 24032723475, 27792851475, 31819383315, 0, 40926204435, 43311981603, 0, 0,
  0, 0, 0, 27792847380, 31819379220, 0, 0, 43257530212, 0, 0, 0, 0,
  0, 0, 0, 0, 40926196245, 43270826133, 0, 0, 0, 0, 0, 0,
  32368697670, 0, 0, 43270903926, 0, 0, 0, 0, 0, 0, 0, 36862825575,
  40049395335, 43270903911, 0, 0, 0, 0, 0, 0, 0, 0, 40049395320, 43305289336,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43305289353, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2303857767, 2503087207, 2706580583, 0, 0, 0, 0, 0, 0,
  0, 0, 2503087208, 2706580584, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2704426633
]⟩, 3, [6, 7, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 93874097, 0, 73894321, 0, 0, 0,
  0, 0, 0, 93877938, 93874098, 0, 73894322, 0, 0, 0, 0, 0,
  0, 93877939, 93874099, 0, 73894323, 0, 0, 0, 0, 0, 0, 93877940,
  93874100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  96044900, 0, 93877937, 93877938, 93877939, 93877940, 0, 0, 93879140, 0, 0, 0,
  93874097, 93874098, 93874099, 93874100, 0, 93879140, 0, 93894500, 94074980, 0, 0, 0,
  0, 0, 0, 0, 93894500, 0, 94078820, 73894817, 73894321, 73894322, 73894323, 0,
  96044900, 0, 94074980, 94078820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 73894817, 0, 0, 0, 0, 0, 0, 0, 0, 0, 73895089,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 73895090, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 73895091, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 96237668, 96241508, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93899620, 0, 0, 0, 0, 0, 0, 97220708, 0, 0, 0,
  0, 0, 73894849, 73894850, 73894851, 0, 97224548, 93895780
]⟩
  edges := 23
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed1 : ShortBoxWitness where
  report := ⟨244948411391, ⟨#[
  0, 0, 230191153825, 302670754465, 384523580065, 444685628065, 0, 0, 654819275425, 697286747185, 0, 0,
  230191153570, 302670754210, 384523579810, 444685627810, 0, 0, 654819275170, 692991779890, 0, 0, 0, 302670752275,
  384523577875, 444685625875, 0, 0, 654819273235, 697286747155, 0, 0, 0, 0, 0, 444685560340,
  0, 0, 0, 696612652900, 0, 0, 0, 0, 0, 0, 0, 0,
  654819142165, 696611403925, 0, 0, 0, 0, 0, 0, 517899198790, 0, 0, 696910190710,
  0, 0, 0, 0, 0, 0, 0, 589805786215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 640799557240, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 697178548105, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10091979825, 14386947105, 18916922145, 24032723745, 27792851745, 32368767649, 36343984801,
  40926204705, 43580421697, 0, 0, 14386947090, 18916922130, 24032723730, 27792851730, 32368767394, 36343984546, 40926204690, 43311986242,
  0, 0, 0, 18916921875, 24032723475, 27792851475, 32368765459, 36343982611, 40926204435, 43311986243, 0, 0,
  0, 0, 0, 27792847380, 32368699924, 0, 0, 43509188452, 0, 0, 0, 0,
  0, 0, 0, 36343851541, 40926196245, 43507939477, 0, 0, 0, 0, 0, 0,
  32368697670, 36862861638, 0, 43538290806, 0, 0, 0, 0, 0, 0, 0, 36862825575,
  40049972327, 43556886919, 0, 0, 0, 0, 0, 0, 0, 0, 40049395320, 43573659256,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43538212745, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 899184194
]⟩, 3, [1, 2]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879201, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 73894817, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879201, 73894817
]⟩
  edges := 25
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed2 : ShortBoxWitness where
  report := ⟨382387364863, ⟨#[
  0, 161471677345, 0, 302670750625, 384523576225, 444685624225, 0, 0, 654819271585, 701581714465, 0, 0,
  249470416450, 302670756370, 384523581970, 444685629970, 0, 0, 654819277330, 701581714450, 0, 0, 0, 302670750115,
  384523575715, 444685623715, 0, 0, 654819271075, 692991779875, 0, 0, 0, 0, 0, 444685498900,
  0, 0, 0, 700639184740, 0, 0, 0, 0, 0, 0, 0, 0,
  654819080725, 700637935765, 0, 0, 0, 0, 0, 0, 517898215750, 0, 0, 701188380790,
  0, 0, 0, 0, 0, 0, 0, 589790057575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 640547899000, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 701456738185, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10091979825, 14386947105, 18916922145, 24032723745, 27792851745, 32368763809, 36343980961,
  40926204705, 43848857153, 0, 0, 14386947090, 18916922130, 24032723730, 27792851730, 32368769554, 36343986706, 40926204690, 43311986242,
  0, 0, 0, 18916921875, 24032723475, 27792851475, 32368763299, 36343980451, 40926204435, 43311986243, 0, 0,
  0, 0, 0, 27792847380, 32368638484, 0, 0, 43777623908, 0, 0, 0, 0,
  0, 0, 0, 36343790101, 40926196245, 43776374933, 0, 0, 0, 0, 0, 0,
  32368697670, 36861878598, 0, 43789949046, 0, 0, 0, 0, 0, 0, 0, 36862825575,
  40034243687, 43824273799, 0, 0, 0, 0, 0, 0, 0, 0, 40049395320, 43841046136,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43789870985, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 899184194
]⟩, 3, [1, 2]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879201, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 73894817, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879201, 73894817
]⟩
  edges := 25
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed3 : ShortBoxWitness where
  report := ⟨657265271807, ⟨#[
  0, 151825900705, 216250410145, 0, 0, 444685558945, 0, 0, 0, 706111689505, 0, 0,
  230191155730, 0, 384523608370, 444685568530, 0, 0, 654819595570, 706111689490, 0, 0, 0, 0,
  384523608355, 444685502995, 0, 0, 654819595555, 706111689235, 0, 0, 0, 0, 0, 444685558180,
  0, 0, 0, 692334462820, 0, 0, 0, 0, 0, 0, 0, 0,
  654819595045, 692333213845, 0, 0, 0, 0, 0, 0, 517899164230, 0, 0, 705214912630,
  0, 0, 0, 0, 0, 0, 0, 589805233255, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 640790709880, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 692884629385, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 14386947090, 0, 24032723730, 0, 0, 0, 40926204690, 44131980562,
  0, 0, 0, 0, 24032723475, 0, 0, 0, 40926204435, 44131980563, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40926196245, 43256281237, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43270825865, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 899184194, 0, 1502045202, 0,
  0, 0, 2557887250, 2758248786, 0, 0, 0, 0, 1502045203, 0, 0, 0,
  2557886995, 2758248787, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2557886997, 2705750165, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2703517577
]⟩, 2, [1, 2, 4, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 73894321, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879201, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 73894817, 73894321, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879201, 73894817
]⟩
  edges := 17
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed4 : ShortBoxWitness where
  report := ⟨1207021085695, ⟨#[
  0, 151506163105, 215930672545, 0, 0, 0, 0, 0, 654819141025, 711227491105, 0, 0,
  225075354130, 302670782770, 0, 444686013490, 0, 0, 654819154450, 711227491090, 0, 0, 0, 302670782755,
  0, 444686013475, 0, 0, 654819088915, 711227490835, 0, 0, 0, 0, 0, 444686013220,
  0, 0, 0, 692334462820, 0, 0, 0, 0, 0, 0, 0, 0,
  654819140005, 692333213845, 0, 0, 0, 0, 0, 0, 517906444870, 0, 0, 692616271990,
  0, 0, 0, 0, 0, 0, 0, 589921723495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 642654553720, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 709509801865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10091979825, 14386947105, 0, 0, 0, 0, 0,
  40926204705, 44451718177, 0, 0, 14386947090, 0, 0, 0, 0, 0, 40926204690, 44451718162,
  0, 0, 0, 0, 0, 0, 0, 0, 40926204435, 44451718163, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 44326741897, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 630748737, 899184193, 0,
  0, 0, 0, 0, 2557887265, 2778232385, 0, 0, 899184194, 0, 0, 0,
  0, 0, 2557887250, 2778232386, 0, 0, 0, 0, 0, 0, 0, 0,
  2557886995, 2778232387, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2769577865
]⟩, 2, [0, 1, 2, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 93877937, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879201, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 73894817, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879201, 73894817
]⟩
  edges := 17
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed5 : ShortBoxWitness where
  report := ⟨3337324864511, ⟨#[
  0, 0, 0, 0, 0, 0, 517906776865, 0, 654825571105, 714987619105, 0, 0,
  0, 0, 0, 0, 517906776850, 0, 654825571090, 714987619090, 0, 0, 0, 0,
  0, 0, 517906776595, 0, 654825570835, 714987618835, 0, 0, 0, 0, 0, 0,
  0, 0, 654825566740, 714987614740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 714090830215, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 709509801865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10091979825, 14386947105, 18916922145, 24032723745, 27792851745, 32369173537, 36350280481,
  40926204705, 44686725921, 0, 0, 14386947090, 18916922130, 24032723730, 27792851730, 32369173522, 36350280466, 40926204690, 44686725906,
  0, 0, 0, 18916921875, 24032723475, 27792851475, 32369173523, 36350280211, 40926204435, 44686725651, 0, 0,
  0, 0, 0, 27792847380, 0, 36350276116, 40926597652, 44686725652, 0, 0, 0, 0,
  0, 0, 0, 0, 40926196245, 0, 0, 0, 0, 0, 0, 0,
  32368697670, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36862825575,
  0, 44629580167, 0, 0, 0, 0, 0, 0, 0, 0, 40049395320, 44344362616,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 44326741897, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 2271891988, 2557912340, 2792920340,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2501985912, 2770421368, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2789417305
]⟩, 3, [3, 7, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 94795953, 0, 0, 0, 0,
  0, 0, 0, 93877938, 0, 94795954, 0, 0, 0, 0, 0, 0,
  0, 93877939, 0, 94795955, 0, 0, 0, 0, 0, 0, 0, 93877940,
  0, 94795956, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  96044900, 0, 93877937, 93877938, 93877939, 93877940, 0, 0, 93879140, 0, 0, 0,
  0, 0, 0, 0, 0, 93879140, 0, 93894500, 0, 0, 94795953, 94795954,
  94795955, 94795956, 0, 0, 93894500, 0, 94078820, 95127396, 0, 0, 0, 0,
  96044900, 0, 0, 94078820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 95127396, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 94796980, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 96241508, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93899620, 0, 0, 0, 0, 0, 94796740, 0, 0, 0, 0,
  94156644, 0, 0, 0, 0, 0, 97224548, 93895780, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 94095204
]⟩
  edges := 17
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed6 : ShortBoxWitness where
  report := ⟨8903602480127, ⟨#[
  0, 0, 0, 0, 0, 0, 507932678305, 0, 640793606305, 0, 0, 0,
  0, 0, 0, 0, 507936082450, 0, 640829327890, 692991779890, 0, 0, 0, 0,
  0, 0, 507919305235, 0, 640560892435, 692991779875, 0, 0, 0, 0, 0, 0,
  0, 0, 640790726500, 692334462820, 0, 0, 0, 0, 0, 0, 507932420245, 0,
  0, 692333213845, 0, 0, 0, 0, 0, 0, 0, 0, 641076406390, 692616271990,
  0, 0, 0, 0, 0, 0, 0, 0, 655541609575, 724057592935, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 723538616665, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  32368697670, 0, 40971350598, 45253599558, 0, 0, 0, 0, 0, 0, 0, 0,
  40971215975, 45253530727, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45221159257, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023039302, 0, 2560700998, 2828345670, 0, 0, 0, 0,
  0, 0, 0, 0, 2503087207, 2828342375, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826322265
]⟩, 2, [5, 6, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 0, 73894577, 0, 0,
  0, 0, 0, 45512865, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 62290081, 0, 0, 0, 0, 0, 0, 0, 0, 0, 79067297,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 95844513, 0, 0,
  96044900, 0, 93877937, 45512865, 62290081, 79067297, 95844513, 0, 74152097, 0, 0, 0,
  0, 0, 0, 0, 0, 74152097, 0, 73906337, 0, 0, 0, 0,
  0, 0, 0, 0, 73906337, 0, 94078820, 73894817, 0, 0, 0, 0,
  96044900, 0, 0, 94078820, 0, 0, 73894577, 0, 0, 0, 0, 0,
  0, 73894817
]⟩
  edges := 17
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed7 : ShortBoxWitness where
  report := ⟨8972321956863, ⟨#[
  0, 0, 0, 0, 0, 0, 507936082465, 0, 640829327905, 697286747185, 0, 0,
  0, 0, 0, 0, 507931629730, 0, 640776829090, 0, 0, 0, 0, 0,
  0, 0, 507973771795, 0, 641132438035, 697286747155, 0, 0, 0, 0, 0, 0,
  0, 0, 640774997860, 696612652900, 0, 0, 0, 0, 0, 0, 507931437205, 0,
  0, 696611403925, 0, 0, 0, 0, 0, 0, 0, 0, 641075423350, 696910190710,
  0, 0, 0, 0, 0, 0, 0, 0, 655558382695, 724057592935, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 723538616665, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  32368697670, 0, 40972398918, 45253599558, 0, 0, 0, 0, 0, 0, 0, 0,
  40972260455, 45253530727, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45221159257, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023039302, 0, 2560766278, 2828345670, 0, 0, 0, 0,
  0, 0, 0, 0, 2503087207, 2723353703, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826322265
]⟩, 2, [5, 6, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 0, 73894578, 0, 0, 0, 0,
  0, 62290082, 0, 0, 0, 0, 0, 0, 0, 0, 0, 79067298,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 95844514, 0, 0,
  96044900, 0, 93877937, 93877938, 62290082, 79067298, 95844514, 0, 74152098, 0, 0, 0,
  0, 0, 0, 0, 0, 74152098, 0, 73906338, 0, 0, 0, 0,
  0, 0, 0, 0, 73906338, 0, 94078820, 73894818, 0, 0, 0, 0,
  96044900, 0, 0, 94078820, 0, 0, 0, 73894578, 0, 0, 0, 0,
  0, 73894818
]⟩
  edges := 17
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed8 : ShortBoxWitness where
  report := ⟨9109760910335, ⟨#[
  0, 0, 0, 0, 0, 0, 507973772065, 0, 641132438305, 701581714465, 0, 0,
  0, 0, 0, 0, 507973772050, 0, 641132438290, 701581714450, 0, 0, 0, 0,
  0, 0, 507914852515, 0, 640508393635, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 640507610980, 700639184740, 0, 0, 0, 0, 0, 0, 507914725525, 0,
  0, 700637935765, 0, 0, 0, 0, 0, 0, 0, 0, 641058711670, 701188380790,
  0, 0, 0, 0, 0, 0, 0, 0, 655575094375, 724057592935, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 723538616665, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  32368697670, 0, 40973443398, 45253599558, 0, 0, 0, 0, 0, 0, 0, 0,
  40973243495, 45253530727, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45221159257, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023956806, 0, 2560827718, 2828345670, 0, 0, 0, 0,
  0, 0, 0, 0, 2503087207, 2740065383, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826322265
]⟩, 2, [5, 6, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93877939, 0, 0, 0, 73894579, 0, 0, 0, 0, 0, 79067299,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 95844515, 0, 0,
  96044900, 0, 93877937, 93877938, 93877939, 79067299, 95844515, 0, 74152099, 0, 0, 0,
  0, 0, 0, 0, 0, 74152099, 0, 73906339, 0, 0, 0, 0,
  0, 0, 0, 0, 73906339, 0, 94078820, 73894819, 0, 0, 0, 0,
  96044900, 0, 0, 94078820, 0, 0, 0, 0, 73894579, 0, 0, 0,
  0, 73894819
]⟩
  edges := 17
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed9 : ShortBoxWitness where
  report := ⟨9384638817279, ⟨#[
  0, 0, 0, 0, 0, 0, 508056654625, 0, 0, 706111689505, 0, 0,
  0, 0, 0, 0, 508056654610, 0, 0, 706111689490, 0, 0, 0, 0,
  0, 0, 508056654355, 0, 0, 706111689235, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 640790341750, 705214912630,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 724057592935, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 723538616665, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 27792851475, 31753540883, 0, 40926204435, 45221171731, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  32368697670, 0, 40031791222, 45253599558, 0, 0, 0, 0, 0, 0, 0, 0,
  40049396359, 45253530727, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45221159257, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1737114131, 2023047699, 0,
  2557886995, 2828354067, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023039302, 0, 2501159030, 2828345670, 0, 0, 0, 0,
  0, 0, 0, 0, 2503087207, 2828342375, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826322265
]⟩, 2, [2, 5, 6, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 73894321, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 73894322, 0, 0, 0, 0, 0,
  0, 93877939, 0, 0, 73894323, 0, 0, 0, 0, 0, 0, 93877940,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 95844516, 0, 0,
  96044900, 96110436, 93877937, 93877938, 93877939, 93877940, 95844516, 0, 93879140, 0, 0, 0,
  0, 0, 0, 0, 0, 93879140, 0, 93894500, 94075044, 0, 0, 0,
  0, 0, 0, 0, 93894500, 0, 94078820, 0, 73894321, 73894322, 73894323, 0,
  96044900, 0, 94075044, 94078820, 0, 0, 0, 0, 0, 0, 96110436
]⟩
  edges := 17
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed10 : ShortBoxWitness where
  report := ⟨9934394631167, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 642776449825, 711227491105, 0, 0,
  0, 0, 0, 0, 0, 0, 642776449810, 711227491090, 0, 0, 0, 0,
  0, 0, 0, 0, 642776449555, 711227490835, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 655606551655, 724057592935, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 723538616665, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10091979825, 14386947105, 18916922145, 24032723745, 27792851745, 0, 0,
  40926204705, 45221172001, 0, 0, 14386947090, 18916922130, 24032723730, 27792851730, 0, 0, 40926204690, 45221171986,
  0, 0, 0, 18916921875, 24032723475, 27792851475, 0, 0, 40926204435, 45221171731, 0, 0,
  0, 0, 0, 27792847380, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40926196245, 45221163541, 0, 0, 0, 0, 0, 0,
  32368697670, 0, 40975409478, 45253599558, 0, 0, 0, 0, 0, 0, 0, 36862825575,
  40975340647, 45253530727, 0, 0, 0, 0, 0, 0, 0, 0, 40049395320, 44344362616,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45221159257, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2560958790, 2828345670, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826322265
]⟩, 3, [5, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93877939, 0, 0, 0, 0, 0, 0, 0, 0, 0, 93877940,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  96044900, 96110436, 93877937, 93877938, 93877939, 93877940, 0, 0, 93879140, 0, 94935908, 93891428,
  0, 0, 0, 0, 0, 93879140, 0, 93894500, 0, 0, 0, 0,
  0, 0, 0, 0, 93894500, 0, 94078820, 95127396, 0, 0, 0, 0,
  96044900, 94935908, 0, 94078820, 0, 0, 0, 0, 0, 0, 96110436, 93891428,
  0, 95127396, 0, 0, 0, 0, 0, 0, 0, 0, 93879473, 73895089,
  0, 0, 0, 0, 0, 0, 0, 0, 93879474, 73895090, 0, 0,
  0, 0, 0, 0, 0, 0, 93879475, 73895091, 0, 0, 0, 0,
  0, 0, 0, 0, 93879476, 0, 94936244, 93891764, 0, 0, 0, 0,
  0, 0, 0, 96241508, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93899620, 0, 0, 93879233, 93879234, 93879235, 93879236, 0, 0, 0, 0,
  0, 0, 73894849, 73894850, 73894851, 0, 97224548, 93895780, 0, 0, 0, 0,
  0, 0, 0, 94936004, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93891524
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed11 : ShortBoxWitness where
  report := ⟨11033906258943, ⟨#[
  0, 0, 0, 0, 0, 0, 509634495265, 0, 0, 714987619105, 0, 0,
  0, 0, 0, 0, 509634495250, 0, 0, 714987619090, 0, 0, 0, 0,
  0, 0, 509634494995, 0, 0, 714987618835, 0, 0, 0, 0, 0, 0,
  509634490900, 0, 0, 714987614740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 640790325895, 724057592935, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 723538616665, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10091979825, 14386947105, 18916922145, 24032723745, 27792851745, 32386601761, 0,
  40926204705, 45221172001, 0, 0, 14386947090, 18916922130, 24032723730, 27792851730, 32386601746, 0, 40926204690, 45221171986,
  0, 0, 0, 18916921875, 24032723475, 27792851475, 32386601491, 0, 40926204435, 45221171731, 0, 0,
  0, 0, 0, 27792847380, 31852155412, 0, 0, 44686725652, 0, 0, 0, 0,
  0, 0, 32386593301, 0, 40926196245, 45221163541, 0, 0, 0, 0, 0, 0,
  32368697670, 0, 0, 45253599558, 0, 0, 0, 0, 0, 0, 0, 36862825575,
  40031775367, 45253530727, 0, 0, 0, 0, 0, 0, 0, 0, 40049395320, 44630676888,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45221159257, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2503087207, 2828342375, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2789417305
]⟩, 3, [6, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 73894321, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 73894322, 0, 0, 0, 0, 0,
  0, 93877939, 0, 0, 73894323, 0, 0, 0, 0, 0, 0, 93877940,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 95914596, 0,
  96044900, 96110436, 93877937, 93877938, 93877939, 93877940, 0, 0, 93879140, 0, 0, 93891428,
  0, 0, 0, 0, 95914596, 93879140, 0, 93894500, 0, 0, 0, 0,
  0, 0, 0, 0, 93894500, 0, 94078820, 93895268, 73894321, 73894322, 73894323, 0,
  96044900, 0, 0, 94078820, 0, 0, 0, 0, 0, 0, 96110436, 93891428,
  0, 93895268, 0, 0, 0, 0, 0, 0, 0, 0, 0, 73895089,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 73895090, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 73895091, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 96241508, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93899620, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 73894849, 73894850, 73894851, 0, 97224548, 93895780
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed12 : ShortBoxWitness where
  report := ⟨18180731839487, ⟨#[
  0, 0, 0, 0, 0, 444690879265, 0, 581509403425, 0, 728120972065, 0, 0,
  0, 0, 0, 444690879250, 0, 581509403410, 0, 728120972050, 0, 0, 0, 0,
  0, 444690878995, 0, 581509403155, 0, 728120971795, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444690870805, 0, 0,
  0, 728120963605, 0, 0, 0, 0, 0, 0, 0, 0, 0, 705214912630,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727244162680, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10091979825, 14386947105, 18916922145, 24032723745, 27792851745, 32374018849, 36344337697,
  40926204705, 45507560225, 0, 0, 14386947090, 18916922130, 24032723730, 27792851730, 32374018834, 36344337682, 40926204690, 45507560210,
  0, 0, 0, 18916921875, 24032723475, 27792851475, 32374018579, 36344337683, 40926204435, 45507559955, 0, 0,
  0, 0, 0, 27792847380, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793179157, 32374010389, 0, 40926196245, 45507559957, 0, 0, 0, 0, 0, 0,
  32368697670, 0, 0, 44058384502, 0, 0, 0, 0, 0, 0, 0, 36862825575,
  0, 45452760167, 0, 0, 0, 0, 0, 0, 0, 0, 40049395320, 45451658872,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2023047699, 2271498771,
  0, 2844222483, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2303857767, 0, 2840728679, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2840675960
]⟩, 3, [2, 6, 7, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 78219185, 0, 73894321, 0, 0, 0,
  0, 0, 0, 0, 78219186, 0, 73894322, 0, 0, 0, 0, 0,
  0, 0, 78219187, 0, 73894323, 0, 0, 0, 0, 0, 0, 93877940,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 95914404, 0,
  96044900, 0, 0, 0, 0, 93877940, 0, 0, 93879140, 0, 0, 0,
  78219185, 78219186, 78219187, 0, 95914404, 93879140, 0, 93894500, 0, 94025572, 0, 0,
  0, 0, 0, 0, 93894500, 0, 94078820, 0, 73894321, 73894322, 73894323, 0,
  96044900, 0, 0, 94078820, 0, 0, 0, 0, 0, 0, 0, 0,
  94025572, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 93879476, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 96241508, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93899620, 0, 0, 0, 0, 0, 93879236, 0, 0, 0, 0,
  94156644, 0, 0, 0, 0, 0, 97224548, 93895780, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 94095204
]⟩
  edges := 17
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed13 : ShortBoxWitness where
  report := ⟨19829999281151, ⟨#[
  0, 0, 0, 0, 0, 0, 517986341665, 581608751905, 0, 714987619105, 0, 0,
  0, 0, 0, 0, 517986341650, 581608751890, 0, 714987619090, 0, 0, 0, 0,
  0, 0, 517986341395, 581608751635, 0, 714987618835, 0, 0, 0, 0, 0, 0,
  0, 581608747540, 0, 714987614740, 0, 0, 0, 0, 0, 0, 517986333205, 0,
  0, 728120963605, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 714090830215, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727244162680, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10091979825, 14386947105, 18916922145, 24032723745, 27792851745, 31852938017, 36950004513,
  40926204705, 45507560225, 0, 0, 14386947090, 18916922130, 24032723730, 27792851730, 31852938002, 36950004498, 40926204690, 45507560210,
  0, 0, 0, 18916921875, 24032723475, 27792851475, 31852937747, 36950004243, 40926204435, 45507559955, 0, 0,
  0, 0, 0, 27792847380, 31852933652, 36350546452, 0, 44686725652, 0, 0, 0, 0,
  0, 0, 32374145557, 36949996053, 40926196245, 45507559957, 0, 0, 0, 0, 0, 0,
  32368697670, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36862825575,
  0, 45452760167, 0, 0, 0, 0, 0, 0, 0, 0, 40049395320, 45451658872,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2303857767, 0, 2840728679, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2840675960
]⟩, 3, [6, 7, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 73894321, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 73894322, 0, 0, 0, 0, 0,
  0, 93877939, 0, 0, 73894323, 0, 0, 0, 0, 0, 0, 93877940,
  94005172, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 95984228,
  96044900, 0, 93877937, 93877938, 93877939, 93877940, 0, 0, 93879140, 0, 0, 0,
  0, 0, 0, 94005172, 0, 93879140, 0, 93894500, 0, 0, 0, 0,
  0, 0, 95984228, 0, 93894500, 0, 94078820, 0, 73894321, 73894322, 73894323, 0,
  96044900, 0, 0, 94078820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93899620, 0, 94030692, 0, 0, 0, 0, 0, 0, 0, 0,
  94156644, 0, 0, 0, 0, 0, 0, 93895780, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 94095204, 0, 0, 94095972, 0, 0,
  0, 0, 0, 94026852, 0, 0, 94157412
]⟩
  edges := 31
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed14 : ShortBoxWitness where
  report := ⟨107543274495, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 692991779890, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 692991779875, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 692334462820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 692333213845, 0, 0, 0, 0, 0, 0, 0, 0, 0, 692334462790,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 692333213785, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  32368697670, 36862825590, 40889357430, 43270899526, 0, 0, 0, 0, 0, 0, 0, 36862825575,
  40889357415, 43288516999, 0, 0, 0, 0, 0, 0, 0, 0, 40049395320, 43305289336,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43270830169, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2018713926, 2303926598, 2555584838, 2703591238, 0, 0, 0, 0,
  0, 0, 0, 2303926599, 2555584839, 2706580583, 0, 0, 0, 0, 0, 0,
  0, 0, 2503087224, 2706580600, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2703521881
]⟩, 2, [5, 6, 7, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 73894321, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 73894322, 0, 0, 0, 0, 0,
  0, 93877939, 0, 0, 73894323, 0, 0, 0, 0, 0, 0, 93877940,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  96044900, 0, 93877937, 93877938, 93877939, 93877940, 0, 0, 93879140, 93894260, 92911220, 0,
  0, 0, 0, 0, 0, 93879140, 0, 93894500, 92911460, 93879201, 0, 0,
  0, 0, 0, 93894260, 93894500, 0, 94078820, 73894817, 73894321, 73894322, 73894323, 0,
  96044900, 92911220, 92911460, 94078820, 0, 0, 0, 0, 0, 0, 0, 0,
  93879201, 73894817
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed15 : ShortBoxWitness where
  report := ⟨107576562687, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 692657354290, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 692602898275, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 692991779620, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 692600600725, 0, 0, 0, 0, 0, 0, 0, 0, 0, 692616271990,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 692616271975, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 692901341065, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 9757554225, 14621955105, 18681914145, 24032719905, 27792851745, 31819383585, 0,
  40926139425, 0, 0, 0, 14621955090, 18681914130, 24032719890, 27792851730, 31819383570, 0, 40926139410, 43311986226,
  0, 0, 0, 17739384675, 0, 27792851475, 31819383315, 0, 0, 43257530211, 0, 0,
  0, 0, 24032719380, 27792847380, 31819379220, 0, 40926138900, 43311981348, 0, 0, 0, 0,
  0, 0, 0, 0, 40926134805, 43287537813, 0, 0, 0, 0, 0, 0,
  32368763190, 0, 0, 43270903926, 0, 0, 0, 0, 0, 0, 0, 36863873895,
  40066168455, 43270903911, 0, 0, 0, 0, 0, 0, 0, 0, 40066168440, 43306333816,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43306333833, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2303857511, 2504135527, 2706645863, 0, 0, 0, 0, 0, 0,
  0, 0, 2504135528, 2706645864, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2705471113
]⟩, 3, [6, 7, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 93874097, 0, 57117105, 0, 0, 0,
  0, 0, 0, 93877938, 93874098, 0, 57117106, 0, 0, 0, 0, 0,
  0, 93877939, 93874099, 0, 0, 0, 0, 0, 0, 0, 0, 93877940,
  93874100, 0, 79267683, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  96044899, 0, 93877937, 93877938, 93877939, 93877940, 0, 0, 93879139, 0, 0, 0,
  93874097, 93874098, 93874099, 93874100, 0, 93879139, 0, 93894499, 94074979, 0, 0, 0,
  0, 0, 0, 0, 93894499, 0, 94078819, 57117601, 57117105, 57117106, 0, 79267683,
  96044899, 0, 94074979, 94078819, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 57117601, 0, 0, 0, 0, 0, 0, 0, 0, 0, 57117873,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 57117874, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 79464291, 0, 0, 0, 0, 0, 0,
  0, 0, 96237667, 96241507, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93899619, 0, 0, 0, 0, 0, 0, 97220707, 0, 0, 0,
  0, 0, 57117633, 57117634, 0, 80447331, 97224547, 93895779
]⟩
  edges := 23
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed16 : ShortBoxWitness where
  report := ⟨105429091327, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 692940477490, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 692940477475, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 692334262420, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 692333414245, 0, 0, 0, 0, 0, 0, 0, 0, 0, 692884641910,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 692884641895, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 692616259465, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10040677425, 14335644705, 19737760545, 23211885345, 27792790305, 31819322145, 0,
  40926266145, 0, 0, 0, 14335644690, 19737760530, 23211885330, 27792790290, 31819322130, 0, 40926266130, 43308848178,
  0, 0, 0, 19737760275, 23211885075, 27792790035, 31819321875, 0, 40926265875, 43308848163, 0, 0,
  0, 0, 0, 0, 0, 0, 40926261780, 43270891668, 0, 0, 0, 0,
  0, 27792781845, 31819313685, 0, 0, 43256481637, 0, 0, 0, 0, 0, 0,
  32367649110, 0, 0, 43270838390, 0, 0, 0, 0, 0, 0, 0, 36846048615,
  39780963975, 43270838375, 0, 0, 0, 0, 0, 0, 0, 0, 39780963960, 43288516216,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43288516233, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2302809447, 2486310247, 2705532263, 0, 0, 0, 0, 0, 0,
  0, 0, 2486310248, 2705532264, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2704430729
]⟩, 3, [6, 7, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 77100721, 77096881, 0, 90671537, 0, 0, 0,
  0, 0, 0, 77100722, 77096882, 0, 90671538, 0, 0, 0, 0, 0,
  0, 77100723, 77096883, 0, 90671539, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 90671540, 0, 0, 0, 0, 0, 0, 95844500, 95905940, 0,
  0, 0, 77100721, 77100722, 77100723, 0, 95844500, 0, 90929300, 0, 0, 0,
  77096881, 77096882, 77096883, 0, 95905940, 90929300, 0, 90683540, 90733460, 0, 0, 0,
  0, 0, 0, 0, 90683540, 0, 90672020, 90672033, 90671537, 90671538, 90671539, 90671540,
  0, 0, 90733460, 90672020, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 90672033, 0, 0, 0, 0, 0, 0, 0, 0, 0, 90672305,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 90672306, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 90672307, 0, 0, 0, 0,
  0, 0, 0, 0, 90733748, 90672308, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 90949780, 0, 0, 0, 0, 0, 90733508, 0, 0, 0, 0,
  0, 0, 90672065, 90672066, 90672067, 90672068, 0, 91011220
]⟩
  edges := 23
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed17 : ShortBoxWitness where
  report := ⟨244948407295, ⟨#[
  0, 0, 233951281825, 298910626465, 384523518625, 444685628065, 0, 0, 654818230945, 696952321585, 0, 0,
  233951281570, 298910626210, 384523518370, 444685627810, 0, 0, 654818230690, 692657354290, 0, 0, 0, 286174840675,
  0, 444685625875, 0, 0, 0, 696881088355, 0, 0, 0, 0, 384523512340, 444685560340,
  0, 0, 654818224660, 697286746900, 0, 0, 0, 0, 0, 0, 0, 0,
  654818159125, 696878790805, 0, 0, 0, 0, 0, 0, 517900247350, 0, 0, 696910190710,
  0, 0, 0, 0, 0, 0, 0, 589822563175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 641067988600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 697195259785, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 9757554225, 14621955105, 18681914145, 24032719905, 27792851745, 32368767649, 36342940321,
  40926139425, 43580421681, 0, 0, 14621955090, 18681914130, 24032719890, 27792851730, 32368767394, 36342940066, 40926139410, 43311986226,
  0, 0, 0, 17739384675, 0, 27792851475, 32368765459, 0, 0, 43509188451, 0, 0,
  0, 0, 24032719380, 27792847380, 32368699924, 36342934036, 40926138900, 43311986228, 0, 0, 0, 0,
  0, 0, 0, 36342868501, 40926134805, 43506890901, 0, 0, 0, 0, 0, 0,
  32368763190, 36863910198, 0, 43538290806, 0, 0, 0, 0, 0, 0, 0, 36863873895,
  40066749287, 43556886919, 0, 0, 0, 0, 0, 0, 0, 0, 40066168440, 43574703736,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43554924425, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1167619634
]⟩, 3, [1, 3]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879201, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 57117601, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879201, 57117601
]⟩
  edges := 25
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed18 : ShortBoxWitness where
  report := ⟨242800935935, ⟨#[
  0, 0, 229370315425, 315804168865, 371390165665, 444684645025, 0, 0, 654820258465, 697235444785, 0, 0,
  229370315170, 315804168610, 371390165410, 444684644770, 0, 0, 654820258210, 692940477490, 0, 0, 0, 315804166675,
  371390163475, 444684642835, 0, 0, 654820256275, 697235444755, 0, 0, 0, 0, 0, 0,
  0, 0, 654820190740, 696612452500, 0, 0, 0, 0, 0, 444684511765, 0, 0,
  0, 696611604325, 0, 0, 0, 0, 0, 0, 517882421590, 0, 0, 697178560630,
  0, 0, 0, 0, 0, 0, 0, 589537351015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 636504594040, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 696910178185, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10040677425, 14335644705, 19737760545, 23211885345, 27792790305, 32367784609, 36344967841,
  40926266145, 43577215297, 0, 0, 14335644690, 19737760530, 23211885330, 27792790290, 32367784354, 36344967586, 40926266130, 43308779842,
  0, 0, 0, 19737760275, 23211885075, 27792790035, 32367782419, 36344965651, 40926265875, 43308779843, 0, 0,
  0, 0, 0, 0, 0, 36344900116, 40926261780, 43508988052, 0, 0, 0, 0,
  0, 27792781845, 32367651349, 0, 0, 43508139877, 0, 0, 0, 0, 0, 0,
  32367649110, 36846084438, 0, 43538225270, 0, 0, 0, 0, 0, 0, 0, 36846048615,
  39781537127, 43573660039, 0, 0, 0, 0, 0, 0, 0, 0, 39780963960, 43556886136,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43538278281, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 895977794
]⟩, 3, [1, 2]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 77101985, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 90672033, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  77101985, 90672033
]⟩
  edges := 25
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed19 : ShortBoxWitness where
  report := ⟨382387360767, ⟨#[
  0, 156120867745, 0, 284969886625, 0, 444685624225, 0, 0, 0, 701816722465, 0, 0,
  0, 298910628370, 384523542850, 444685629970, 0, 0, 654818547010, 701816722450, 0, 0, 0, 0,
  0, 444685623715, 0, 0, 0, 692602898275, 0, 0, 0, 0, 384523542820, 444685498900,
  0, 0, 654818546980, 701816721940, 0, 0, 0, 0, 0, 0, 0, 0,
  654818546725, 692600600725, 0, 0, 0, 0, 0, 0, 517900212790, 0, 0, 701188380790,
  0, 0, 0, 0, 0, 0, 0, 589822010215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 641059141240, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 692901341065, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18681914130, 24032719890, 0, 0, 0, 40926139410, 43863545106,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 24032719380, 0, 0, 0, 40926138900, 43863545108, 0, 0, 0, 0,
  0, 0, 0, 0, 40926134805, 43255232661, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43287537545, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1167619634, 1502044946, 0,
  0, 0, 2557883410, 2741471570, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1502044948, 0, 0, 0, 2557882900, 2741471572,
  0, 0, 0, 0, 0, 0, 0, 0, 2557882901, 2704701589, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2703452041
]⟩, 2, [1, 3, 4, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 57117105, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879201, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 57117601, 57117105, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879201, 57117601
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed20 : ShortBoxWitness where
  report := ⟨380239889407, ⟨#[
  0, 160650838945, 0, 315804165025, 371390161825, 444684641185, 0, 0, 654820254625, 701530412065, 0, 0,
  249467210050, 315804170770, 371390167570, 444684646930, 0, 0, 654820260370, 701530412050, 0, 0, 0, 315804164515,
  371390161315, 444684640675, 0, 0, 654820254115, 692940477475, 0, 0, 0, 0, 0, 0,
  0, 0, 654820129300, 700638984340, 0, 0, 0, 0, 0, 444684450325, 0, 0,
  0, 700638136165, 0, 0, 0, 0, 0, 0, 517881438550, 0, 0, 701456750710,
  0, 0, 0, 0, 0, 0, 0, 589521622375, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 636252935800, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 701188368265, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10040677425, 14335644705, 19737760545, 23211885345, 27792790305, 32367780769, 36344964001,
  40926266145, 43845650753, 0, 0, 14335644690, 19737760530, 23211885330, 27792790290, 32367786514, 36344969746, 40926266130, 43308779842,
  0, 0, 0, 19737760275, 23211885075, 27792790035, 32367780259, 36344963491, 40926265875, 43308779843, 0, 0,
  0, 0, 0, 0, 0, 36344838676, 40926261780, 43777423508, 0, 0, 0, 0,
  0, 27792781845, 32367589909, 0, 0, 43776575333, 0, 0, 0, 0, 0, 0,
  32367649110, 36845101398, 0, 43789883510, 0, 0, 0, 0, 0, 0, 0, 36846048615,
  39765808487, 43841046919, 0, 0, 0, 0, 0, 0, 0, 0, 39780963960, 43824273016,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43789936521, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 895977794
]⟩, 3, [1, 2]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 77101985, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 90672033, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  77101985, 90672033
]⟩
  edges := 25
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed21 : ShortBoxWitness where
  report := ⟨451106841599, ⟨#[
  0, 181287810625, 249738851905, 302670756385, 384523581985, 444685629985, 0, 0, 654819277345, 701581714465, 0, 0,
  0, 302670746530, 384523572130, 444685620130, 0, 0, 654819267490, 701581714450, 0, 0, 0, 302670746275,
  384523571875, 444685619875, 0, 0, 654819267235, 697286747155, 0, 0, 0, 0, 0, 444685591060,
  0, 0, 0, 700639184740, 0, 0, 0, 0, 0, 0, 0, 0,
  654819172885, 700637935765, 0, 0, 0, 0, 0, 0, 517899690310, 0, 0, 701188380790,
  0, 0, 0, 0, 0, 0, 0, 589813650535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 640925386360, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 701456738185, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10091979825, 14386947105, 18916922145, 24032723745, 27792851745, 32368769569, 36343986721,
  40926204705, 43580421697, 0, 0, 14386947090, 18916922130, 24032723730, 27792851730, 32368759714, 36343976866, 40926204690, 43848857154,
  0, 0, 0, 18916921875, 24032723475, 27792851475, 32368759459, 36343976611, 40926204435, 43580421699, 0, 0,
  0, 0, 0, 27792847380, 32368730644, 0, 0, 43509188452, 0, 0, 0, 0,
  0, 0, 0, 36343882261, 40926196245, 43507939477, 0, 0, 0, 0, 0, 0,
  32368697670, 36863353158, 0, 43789949046, 0, 0, 0, 0, 0, 0, 0, 36862825575,
  40057836647, 43824273799, 0, 0, 0, 0, 0, 0, 0, 0, 40049395320, 43841046136,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43789870985, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 899184193
]⟩, 3, [0, 2]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879202, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 73894818, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879202, 73894818
]⟩
  edges := 25
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed22 : ShortBoxWitness where
  report := ⟨451106837503, ⟨#[
  0, 181302498625, 0, 298910628385, 384523543105, 444685629985, 0, 0, 654818551105, 701816722465, 0, 0,
  0, 280674919330, 0, 444685620130, 0, 0, 0, 701816722450, 0, 0, 0, 0,
  0, 444685619875, 0, 0, 0, 696881088355, 0, 0, 0, 0, 384523543060, 444685591060,
  0, 0, 654818551060, 701816721940, 0, 0, 0, 0, 0, 0, 0, 0,
  654818550805, 696878790805, 0, 0, 0, 0, 0, 0, 517900151350, 0, 0, 701188380790,
  0, 0, 0, 0, 0, 0, 0, 589821027175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 641043412600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 697195259785, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 18681914145, 24032719905, 0, 0, 0,
  40926139425, 43863545121, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 24032719380, 0, 0, 0, 40926138900, 43863545108, 0, 0, 0, 0,
  0, 0, 0, 0, 40926134805, 43506890901, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43554924425, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1167619633,
  1502044961, 0, 0, 0, 2557883425, 2741471569, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1502044948, 0, 0, 0, 2557882900, 2741471572,
  0, 0, 0, 0, 0, 0, 0, 0, 2557882901, 2721478805, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719180681
]⟩, 2, [0, 3, 4, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 57117106, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879202, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 57117602, 0, 57117106, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879202, 57117602
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed23 : ShortBoxWitness where
  report := ⟨448959366143, ⟨#[
  0, 181284604225, 249735645505, 315804170785, 371390167585, 444684646945, 0, 0, 654820260385, 701530412065, 0, 0,
  0, 315804160930, 371390157730, 444684637090, 0, 0, 654820250530, 701530412050, 0, 0, 0, 315804160675,
  371390157475, 444684636835, 0, 0, 654820250275, 697235444755, 0, 0, 0, 0, 0, 0,
  0, 0, 654820221460, 700638984340, 0, 0, 0, 0, 0, 444684542485, 0, 0,
  0, 700638136165, 0, 0, 0, 0, 0, 0, 517882913110, 0, 0, 701456750710,
  0, 0, 0, 0, 0, 0, 0, 589545215335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 636630423160, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 701188368265, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10040677425, 14335644705, 19737760545, 23211885345, 27792790305, 32367786529, 36344969761,
  40926266145, 43577215297, 0, 0, 14335644690, 19737760530, 23211885330, 27792790290, 32367776674, 36344959906, 40926266130, 43845650754,
  0, 0, 0, 19737760275, 23211885075, 27792790035, 32367776419, 36344959651, 40926265875, 43577215299, 0, 0,
  0, 0, 0, 0, 0, 36344930836, 40926261780, 43508988052, 0, 0, 0, 0,
  0, 27792781845, 32367682069, 0, 0, 43508139877, 0, 0, 0, 0, 0, 0,
  32367649110, 36846575958, 0, 43789883510, 0, 0, 0, 0, 0, 0, 0, 36846048615,
  39789401447, 43841046919, 0, 0, 0, 0, 0, 0, 0, 0, 39780963960, 43824273016,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43789936521, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 895977793
]⟩, 3, [0, 2]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 77101986, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 90672034, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  77101986, 90672034
]⟩
  edges := 25
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed24 : ShortBoxWitness where
  report := ⟨657265267711, ⟨#[
  0, 161471673505, 233951274145, 0, 384523510945, 444685558945, 0, 0, 654818223265, 705876681505, 0, 0,
  233951283730, 318189893170, 384523520530, 444685568530, 0, 0, 654818232850, 705876681490, 0, 0, 0, 318135437155,
  0, 444685502995, 0, 0, 0, 704934152035, 0, 0, 0, 0, 384523510180, 444685558180,
  0, 0, 654818222500, 692991779620, 0, 0, 0, 0, 0, 0, 0, 0,
  654818036245, 704931854485, 0, 0, 0, 0, 0, 0, 517898281270, 0, 0, 705214912630,
  0, 0, 0, 0, 0, 0, 0, 589791105895, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 640564672120, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 705751639945, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 9757554225, 14621955105, 18681914145, 24032719905, 27792851745, 32368698529, 36342932641,
  40926139425, 44117292593, 0, 0, 14621955090, 18681914130, 24032719890, 27792851730, 32368708114, 36342942226, 40926139410, 43311986226,
  0, 0, 0, 17739384675, 0, 27792851475, 32368642579, 0, 0, 44046059363, 0, 0,
  0, 0, 24032719380, 27792847380, 32368697764, 36342931876, 40926138900, 43311986228, 0, 0, 0, 0,
  0, 0, 0, 36342745621, 40926134805, 44043761813, 0, 0, 0, 0, 0, 0,
  32368763190, 36861944118, 0, 44058384502, 0, 0, 0, 0, 0, 0, 0, 36863873895,
  40035292007, 44075932039, 0, 0, 0, 0, 0, 0, 0, 0, 40066168440, 44109477496,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 44058240905, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1167619634
]⟩, 3, [1, 3]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879201, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 57117601, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879201, 57117601
]⟩
  edges := 25
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed25 : ShortBoxWitness where
  report := ⟨655117796351, ⟨#[
  0, 151774598305, 216199107745, 0, 0, 0, 0, 0, 654820189345, 706932527905, 0, 0,
  229370317330, 0, 371390193970, 444684965170, 0, 0, 654820198930, 706932527890, 0, 0, 0, 0,
  371390193955, 444684965155, 0, 0, 654820133395, 706932527635, 0, 0, 0, 0, 0, 0,
  0, 0, 654820188580, 692334262420, 0, 0, 0, 0, 0, 444684964645, 0, 0,
  0, 692333414245, 0, 0, 0, 0, 0, 0, 517889667670, 0, 0, 692884641910,
  0, 0, 0, 0, 0, 0, 0, 589653288295, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 638359590520, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 705214900105, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10040677425, 14335644705, 0, 0, 0, 0, 0,
  40926266145, 44183282977, 0, 0, 14335644690, 0, 0, 0, 0, 0, 40926266130, 44183282962,
  0, 0, 0, 0, 0, 0, 0, 0, 40926265875, 44183282963, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 44058371977, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 627542337, 895977793, 0,
  0, 0, 0, 0, 2557891361, 2761455185, 0, 0, 895977794, 0, 0, 0,
  0, 0, 2557891346, 2761455186, 0, 0, 0, 0, 0, 0, 0, 0,
  2557891091, 2761455187, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2752866185
]⟩, 2, [0, 1, 2, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 77100721, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 77100721, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 77101985, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 90672033, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  77101985, 90672033
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed26 : ShortBoxWitness where
  report := ⟨725984748543, ⟨#[
  0, 181570934065, 230191155745, 0, 384523608625, 444685568545, 0, 0, 654819599665, 706111689505, 0, 0,
  211955442850, 0, 0, 444685554850, 0, 0, 0, 706111689490, 0, 0, 0, 0,
  384523608595, 444685656595, 0, 0, 654819599635, 706111689235, 0, 0, 0, 0, 0, 444685554340,
  0, 0, 0, 696612652900, 0, 0, 0, 0, 0, 0, 0, 0,
  654819599125, 696611403925, 0, 0, 0, 0, 0, 0, 517899102790, 0, 0, 705214912630,
  0, 0, 0, 0, 0, 0, 0, 589804250215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 640774981240, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 697178548105, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 14386947105, 0, 24032723745, 0, 0, 0,
  40926204705, 44131980577, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 24032723475, 0, 0, 0, 40926204435, 44131980563, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40926196245, 43507939477, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43538212745, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 899184193, 0,
  1502045217, 0, 0, 0, 2557887265, 2758248785, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1502045203, 0, 0, 0,
  2557886995, 2758248787, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2557886997, 2722527381, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719246217
]⟩, 2, [0, 2, 4, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 73894322, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879202, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 73894818, 0, 73894322, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879202, 73894818
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed27 : ShortBoxWitness where
  report := ⟨725984744447, ⟨#[
  0, 181556246065, 233951283745, 318458328625, 384523520545, 444685568545, 0, 0, 654818232865, 705876681505, 0, 0,
  233951270050, 0, 384523506850, 444685554850, 0, 0, 654818219170, 705876681490, 0, 0, 0, 318387095395,
  0, 444685656595, 0, 0, 0, 704934152035, 0, 0, 0, 0, 384523506340, 444685554340,
  0, 0, 654818218660, 697286746900, 0, 0, 0, 0, 0, 0, 0, 0,
  654818189845, 704931854485, 0, 0, 0, 0, 0, 0, 517900738870, 0, 0, 705214912630,
  0, 0, 0, 0, 0, 0, 0, 589830427495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 641193817720, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 705751639945, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 9757554225, 14621955105, 18681914145, 24032719905, 27792851745, 32368708129, 36342942241,
  40926139425, 43580421681, 0, 0, 14621955090, 18681914130, 24032719890, 27792851730, 32368694434, 36342928546, 40926139410, 44117292594,
  0, 0, 0, 17739384675, 0, 27792851475, 32368796179, 0, 0, 43509188451, 0, 0,
  0, 0, 24032719380, 27792847380, 32368693924, 36342928036, 40926138900, 43580421684, 0, 0, 0, 0,
  0, 0, 0, 36342899221, 40926134805, 43506890901, 0, 0, 0, 0, 0, 0,
  32368763190, 36864401718, 0, 44058384502, 0, 0, 0, 0, 0, 0, 0, 36863873895,
  40074613607, 44075932039, 0, 0, 0, 0, 0, 0, 0, 0, 40066168440, 44109477496,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 44058240905, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1167619633
]⟩, 3, [0, 3]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879202, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 57117602, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879202, 57117602
]⟩
  edges := 25
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed28 : ShortBoxWitness where
  report := ⟨723837273087, ⟨#[
  0, 181622236465, 229370317345, 0, 371390194225, 444684969265, 0, 0, 654820198945, 706932527905, 0, 0,
  211904140450, 0, 0, 0, 0, 0, 654820185250, 706932527890, 0, 0, 0, 0,
  371390194195, 444684969235, 0, 0, 654820286995, 706932527635, 0, 0, 0, 0, 0, 0,
  0, 0, 654820184740, 696612452500, 0, 0, 0, 0, 0, 444684968725, 0, 0,
  0, 696611604325, 0, 0, 0, 0, 0, 0, 517889732950, 0, 0, 697178560630,
  0, 0, 0, 0, 0, 0, 0, 589654332775, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 638376302200, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 705214900105, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10040677425, 14335644705, 0, 0, 0, 0, 0,
  40926266145, 44183282977, 0, 0, 14335644690, 0, 0, 0, 0, 0, 40926266130, 44183282962,
  0, 0, 0, 0, 0, 0, 0, 0, 40926265875, 44183282963, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 44058371977, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 627542337, 895977793, 0,
  0, 0, 0, 0, 2557891361, 2761455185, 0, 0, 895977794, 0, 0, 0,
  0, 0, 2557891346, 2761455186, 0, 0, 0, 0, 0, 0, 0, 0,
  2557891091, 2761455187, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719311753
]⟩, 2, [0, 1, 2, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 77100722, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 77100722, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 77101986, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 90672034, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  77101986, 90672034
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed29 : ShortBoxWitness where
  report := ⟨863423702015, ⟨#[
  0, 161471679025, 250290410785, 0, 384523608865, 444685656865, 0, 0, 654819603745, 706111689505, 0, 0,
  250290410770, 0, 384523608850, 444685656850, 0, 0, 654819603730, 706111689490, 0, 0, 0, 0,
  0, 444685489315, 0, 0, 0, 706111689235, 0, 0, 0, 0, 0, 444685489060,
  0, 0, 0, 700639184740, 0, 0, 0, 0, 0, 0, 0, 0,
  654819602965, 700637935765, 0, 0, 0, 0, 0, 0, 517898058310, 0, 0, 705214912630,
  0, 0, 0, 0, 0, 0, 0, 589787538535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 640507594360, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 701456738185, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10091979825, 0, 0, 24032723745, 0, 0, 0,
  40926204705, 44131980577, 0, 0, 0, 0, 24032723730, 0, 0, 0, 40926204690, 44131980562,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40926196245, 43776374933, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43789870985, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 630748737, 0, 0,
  1502045217, 0, 0, 0, 2557887265, 2758248785, 0, 0, 0, 0, 1502045202, 0,
  0, 0, 2557887250, 2758248786, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2557886997, 2739304597, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736023433
]⟩, 2, [0, 1, 4, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 73894323, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879203, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 73894819, 0, 0, 73894323, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879203, 73894819
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed30 : ShortBoxWitness where
  report := ⟨863423697919, ⟨#[
  0, 161471674945, 0, 318741452065, 384523543585, 444685656865, 0, 0, 654818559265, 705876681505, 0, 0,
  0, 318741452050, 384523543570, 444685656850, 0, 0, 654818559250, 705876681490, 0, 0, 0, 0,
  0, 444685489315, 0, 0, 0, 704934152035, 0, 0, 0, 0, 0, 444685489060,
  0, 0, 0, 701816721940, 0, 0, 0, 0, 0, 0, 0, 0,
  654818558485, 704931854485, 0, 0, 0, 0, 0, 0, 517898062390, 0, 0, 705214912630,
  0, 0, 0, 0, 0, 0, 0, 589787603815, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 640508638840, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 705751639945, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 9757554225, 0, 0, 24032719905, 0, 0, 0,
  40926139425, 43863545121, 0, 0, 0, 0, 24032719890, 0, 0, 0, 40926139410, 43863545106,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40926134805, 44043761813, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 44058240905, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 630748721, 0, 0,
  1502044961, 0, 0, 0, 2557883425, 2741471569, 0, 0, 0, 0, 1502044946, 0,
  0, 0, 2557883410, 2741471570, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2557882901, 2755033237, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2752735113
]⟩, 2, [0, 1, 4, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 79267683, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879203, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 78350179, 0, 0, 0, 79267683,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879203, 78350179
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed31 : ShortBoxWitness where
  report := ⟨861276226559, ⟨#[
  0, 160650840625, 250341713185, 0, 371390194465, 444684973345, 0, 0, 654820287265, 706932527905, 0, 0,
  250341713170, 0, 371390194450, 444684973330, 0, 0, 654820287250, 706932527890, 0, 0, 0, 0,
  0, 0, 0, 0, 654820119715, 706932527635, 0, 0, 0, 0, 0, 0,
  0, 0, 654820119460, 700638984340, 0, 0, 0, 0, 0, 444684972565, 0, 0,
  0, 700638136165, 0, 0, 0, 0, 0, 0, 517889794390, 0, 0, 701456750710,
  0, 0, 0, 0, 0, 0, 0, 589655315815, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 638392030840, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 705214900105, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10040677425, 14335644705, 0, 0, 0, 0, 0,
  40926266145, 44183282977, 0, 0, 14335644690, 0, 0, 0, 0, 0, 40926266130, 44183282962,
  0, 0, 0, 0, 0, 0, 0, 0, 40926265875, 44183282963, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43789936521, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 627542337, 895977793, 0,
  0, 0, 0, 0, 2557891361, 2761455185, 0, 0, 895977794, 0, 0, 0,
  0, 0, 2557891346, 2761455186, 0, 0, 0, 0, 0, 0, 0, 0,
  2557891091, 2761455187, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736088969
]⟩, 2, [0, 1, 2, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 77100723, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 77100723, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 77101987, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 90672035, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  77101987, 90672035
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed32 : ShortBoxWitness where
  report := ⟨1207021081599, ⟨#[
  0, 155532694945, 0, 284381713825, 0, 0, 0, 0, 654818157985, 711227487265, 0, 0,
  233951306050, 289499863570, 0, 444686013490, 0, 0, 654818171410, 711227487250, 0, 0, 0, 283909916515,
  0, 444686013475, 0, 0, 0, 692602898275, 0, 0, 0, 0, 0, 444686013220,
  0, 0, 654818040340, 711227486740, 0, 0, 0, 0, 0, 0, 0, 0,
  654818156965, 692600600725, 0, 0, 0, 0, 0, 0, 517906448950, 0, 0, 692616271990,
  0, 0, 0, 0, 0, 0, 0, 589921788775, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 642655598200, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 709778171785, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 9757554225, 0, 18681914145, 0, 0, 0, 0,
  40926139425, 44451717921, 0, 0, 0, 18681914130, 0, 0, 0, 0, 40926139410, 44451717906,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40926138900, 44451717908, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 44326676361, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 630748721, 0, 1167619633,
  0, 0, 0, 0, 2557883425, 2778232369, 0, 0, 0, 1167619634, 0, 0,
  0, 0, 2557883410, 2778232370, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2557882900, 2778232372,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2769512329
]⟩, 2, [0, 1, 3, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 93877937, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879201, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 57117601, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879201, 57117601
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed33 : ShortBoxWitness where
  report := ⟨1204873610239, ⟨#[
  0, 151557465505, 215981974945, 0, 0, 444684510625, 0, 0, 0, 710406652705, 0, 0,
  225896192530, 315804197170, 0, 444684524050, 0, 0, 654820643890, 710406652690, 0, 0, 0, 315804197155,
  0, 444684458515, 0, 0, 654820643875, 710406652435, 0, 0, 0, 0, 0, 0,
  0, 0, 654820643620, 692334262420, 0, 0, 0, 0, 0, 444684509605, 0, 0,
  0, 692333414245, 0, 0, 0, 0, 0, 0, 517882387030, 0, 0, 709509814390,
  0, 0, 0, 0, 0, 0, 0, 589536798055, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 636495746680, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 692616259465, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 14335644690, 19737760530, 0, 0, 0, 0, 40926266130, 44400415762,
  0, 0, 0, 19737760275, 0, 0, 0, 0, 40926265875, 44400415763, 0, 0,
  0, 0, 0, 0, 0, 0, 40926261780, 43257329812, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43270891401, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 895977794, 1233610002, 0, 0,
  0, 0, 2557891346, 2775025986, 0, 0, 0, 1233610003, 0, 0, 0, 0,
  2557891091, 2775025987, 0, 0, 0, 0, 0, 0, 0, 0, 2557891092, 2706798740,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2703583113
]⟩, 2, [1, 2, 3, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 90671537, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 77101985, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 90672033, 90671537, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  77101985, 90672033
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed34 : ShortBoxWitness where
  report := ⟨1275740562431, ⟨#[
  0, 181890671665, 225075354145, 302670783025, 0, 444686017585, 0, 0, 654819154465, 711227491105, 0, 0,
  211635705250, 0, 0, 0, 0, 0, 654819136930, 711227491090, 0, 0, 0, 302670782995,
  0, 444686017555, 0, 0, 654819303955, 711227490835, 0, 0, 0, 0, 0, 444686017300,
  0, 0, 0, 696612652900, 0, 0, 0, 0, 0, 0, 0, 0,
  654819136165, 696611403925, 0, 0, 0, 0, 0, 0, 517906510150, 0, 0, 696910190710,
  0, 0, 0, 0, 0, 0, 0, 589922767975, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 642671265400, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 709509801865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10091979825, 14386947105, 0, 0, 0, 0, 0,
  40926204705, 44451718177, 0, 0, 14386947090, 0, 0, 0, 0, 0, 40926204690, 44451718162,
  0, 0, 0, 0, 0, 0, 0, 0, 40926204435, 44451718163, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 44326741897, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 630748737, 899184193, 0,
  0, 0, 0, 0, 2557887265, 2778232385, 0, 0, 899184194, 0, 0, 0,
  0, 0, 2557887250, 2778232386, 0, 0, 0, 0, 0, 0, 0, 0,
  2557886995, 2778232387, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719246217
]⟩, 2, [0, 1, 2, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879202, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 73894818, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879202, 73894818
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed35 : ShortBoxWitness where
  report := ⟨1275740558335, ⟨#[
  0, 181890671425, 233951306305, 289499863585, 0, 444686017585, 0, 0, 654818171425, 711227487265, 0, 0,
  0, 280086746530, 0, 0, 0, 0, 654818153890, 711227487250, 0, 0, 0, 279883384675,
  0, 444686017555, 0, 0, 0, 696881088355, 0, 0, 0, 0, 0, 444686017300,
  0, 0, 654818255380, 711227486740, 0, 0, 0, 0, 0, 0, 0, 0,
  654818153125, 696878790805, 0, 0, 0, 0, 0, 0, 517906514230, 0, 0, 696910190710,
  0, 0, 0, 0, 0, 0, 0, 589922833255, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 642672309880, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 709778171785, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 9757554225, 0, 18681914145, 0, 0, 0, 0,
  40926139425, 44451717921, 0, 0, 0, 18681914130, 0, 0, 0, 0, 40926139410, 44451717906,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40926138900, 44451717908, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 44326676361, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 630748721, 0, 1167619633,
  0, 0, 0, 0, 2557883425, 2778232369, 0, 0, 0, 1167619634, 0, 0,
  0, 0, 2557883410, 2778232370, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2557882900, 2778232372,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719180681
]⟩, 2, [0, 1, 3, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879202, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 57117602, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879202, 57117602
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed36 : ShortBoxWitness where
  report := ⟨1273593086975, ⟨#[
  0, 181839369265, 225896192545, 315804197425, 0, 444684524065, 0, 0, 654820647985, 710406652705, 0, 0,
  211687007650, 0, 0, 444684506530, 0, 0, 0, 710406652690, 0, 0, 0, 315804197395,
  0, 444684673555, 0, 0, 654820647955, 710406652435, 0, 0, 0, 0, 0, 0,
  0, 0, 654820647700, 696612452500, 0, 0, 0, 0, 0, 444684505765, 0, 0,
  0, 696611604325, 0, 0, 0, 0, 0, 0, 517882325590, 0, 0, 709509814390,
  0, 0, 0, 0, 0, 0, 0, 589535815015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 636480018040, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 696910178185, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 14335644705, 19737760545, 0, 0, 0, 0,
  40926266145, 44400415777, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 19737760275, 0, 0, 0, 0, 40926265875, 44400415763, 0, 0,
  0, 0, 0, 0, 0, 0, 40926261780, 43508988052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43538278281, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 895977793, 1233610017,
  0, 0, 0, 0, 2557891361, 2775025985, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1233610003, 0, 0, 0, 0,
  2557891091, 2775025987, 0, 0, 0, 0, 0, 0, 0, 0, 2557891092, 2723575956,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719311753
]⟩, 2, [0, 2, 3, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 90671538, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 77101986, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 90672034, 0, 90671538, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  77101986, 90672034
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed37 : ShortBoxWitness where
  report := ⟨1413179515903, ⟨#[
  0, 156355877425, 250610148385, 302670783265, 0, 444686021665, 0, 0, 654819304225, 711227491105, 0, 0,
  250610148370, 302670783250, 0, 444686021650, 0, 0, 654819304210, 711227491090, 0, 0, 0, 0,
  0, 0, 0, 0, 654819071395, 711227490835, 0, 0, 0, 0, 0, 444686021140,
  0, 0, 0, 700639184740, 0, 0, 0, 0, 0, 0, 0, 0,
  654819070885, 700637935765, 0, 0, 0, 0, 0, 0, 517906571590, 0, 0, 701188380790,
  0, 0, 0, 0, 0, 0, 0, 589923751015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 642686994040, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 709509801865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10091979825, 14386947105, 0, 0, 0, 0, 0,
  40926204705, 44451718177, 0, 0, 14386947090, 0, 0, 0, 0, 0, 40926204690, 44451718162,
  0, 0, 0, 0, 0, 0, 0, 0, 40926204435, 44451718163, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43789870985, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 630748737, 899184193, 0,
  0, 0, 0, 0, 2557887265, 2778232385, 0, 0, 899184194, 0, 0, 0,
  0, 0, 2557887250, 2778232386, 0, 0, 0, 0, 0, 0, 0, 0,
  2557886995, 2778232387, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736023433
]⟩, 2, [0, 1, 2, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93877939, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 93877939, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879203, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 73894819, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879203, 73894819
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed38 : ShortBoxWitness where
  report := ⟨1411032040447, ⟨#[
  0, 157176715825, 250558845985, 315804197665, 0, 444684673825, 0, 0, 654820652065, 710406652705, 0, 0,
  250558845970, 315804197650, 0, 444684673810, 0, 0, 654820652050, 710406652690, 0, 0, 0, 0,
  0, 444684440995, 0, 0, 0, 710406652435, 0, 0, 0, 0, 0, 0,
  0, 0, 654820651540, 700638984340, 0, 0, 0, 0, 0, 444684440485, 0, 0,
  0, 700638136165, 0, 0, 0, 0, 0, 0, 517881281110, 0, 0, 709509814390,
  0, 0, 0, 0, 0, 0, 0, 589519103335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 636212631160, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 701188368265, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10040677425, 0, 19737760545, 0, 0, 0, 0,
  40926266145, 44400415777, 0, 0, 0, 19737760530, 0, 0, 0, 0, 40926266130, 44400415762,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40926261780, 43777423508, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43789936521, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 627542337, 0, 1233610017,
  0, 0, 0, 0, 2557891361, 2775025985, 0, 0, 0, 1233610002, 0, 0,
  0, 0, 2557891346, 2775025986, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2557891092, 2740353172,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736088969
]⟩, 2, [0, 1, 3, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 90671539, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 77101987, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 90672035, 0, 0, 90671539, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  77101987, 90672035
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed39 : ShortBoxWitness where
  report := ⟨1688057418751, ⟨#[
  0, 157397055025, 233951306785, 319329624865, 0, 444686025505, 0, 0, 654818255905, 705876681505, 0, 0,
  233951306770, 319329624850, 0, 444686025490, 0, 0, 654818255890, 705876681490, 0, 0, 0, 0,
  0, 444686025235, 0, 0, 0, 704934152035, 0, 0, 0, 0, 0, 0,
  0, 0, 654818022820, 711227486740, 0, 0, 0, 0, 0, 0, 0, 0,
  654818022565, 704931854485, 0, 0, 0, 0, 0, 0, 517906637110, 0, 0, 705214912630,
  0, 0, 0, 0, 0, 0, 0, 589924799335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 642703767160, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 709778171785, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 9757554225, 0, 18681914145, 0, 0, 0, 0,
  40926139425, 44451717921, 0, 0, 0, 18681914130, 0, 0, 0, 0, 40926139410, 44451717906,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40926138900, 44451717908, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 44058240905, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 630748721, 0, 1167619633,
  0, 0, 0, 0, 2557883425, 2778232369, 0, 0, 0, 1167619634, 0, 0,
  0, 0, 2557883410, 2778232370, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2557882900, 2778232372,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2752735113
]⟩, 2, [0, 1, 3, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 93877940,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 93877940, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879204, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 78350179, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879204, 78350179
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed40 : ShortBoxWitness where
  report := ⟨3337325126655, ⟨#[
  0, 0, 0, 0, 0, 456768570145, 517906776865, 589927236385, 654825571105, 714987619105, 0, 0,
  0, 0, 0, 456768570130, 517906776850, 589927236370, 654825571090, 714987619090, 0, 0, 0, 0,
  0, 456768569875, 517906776595, 589927236115, 654825570835, 714987618835, 0, 0, 0, 0, 0, 0,
  0, 0, 654825566740, 714987614740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 654784468390, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 714090830215, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 714914010520, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 709509801865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10091979825, 14386947105, 18916922145, 24032723745, 27792851745, 32369173537, 36350280481,
  40171422497, 44451709729, 0, 0, 14386947090, 18916922130, 24032723730, 27792851730, 32369173522, 36350280466, 40171422482, 44451709714,
  0, 0, 0, 18916921875, 24032723475, 27792851475, 32369173523, 36350280211, 40171422227, 44451709459, 0, 0,
  0, 0, 0, 27792847380, 0, 36350276116, 40926597652, 44686725652, 0, 0, 0, 0,
  0, 0, 0, 0, 40926196245, 0, 0, 0, 0, 0, 0, 0,
  32368697670, 36862825590, 40923960742, 0, 0, 0, 0, 0, 0, 0, 0, 36862825575,
  0, 44629580167, 0, 0, 0, 0, 0, 0, 0, 0, 40049395320, 44344362616,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 44682125657, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2503087224, 2771522680, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2789417305
]⟩, 3, [7, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 93877940,
  0, 94795956, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  96044900, 0, 0, 0, 0, 93877940, 0, 0, 93879140, 93894260, 0, 0,
  0, 0, 0, 0, 0, 93879140, 0, 93894500, 0, 0, 0, 0,
  0, 94795956, 0, 93894260, 93894500, 0, 94078820, 0, 0, 0, 0, 0,
  96044900, 0, 0, 94078820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 94796980, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 96241508, 0, 96249460, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 95204980, 0, 0, 0, 94796740, 0, 0, 0, 0,
  94156644, 0, 0, 0, 0, 0, 97224548, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 94095204, 0, 0, 0, 0, 0,
  0, 0, 97232500, 95143540
]⟩
  edges := 31
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed41 : ShortBoxWitness where
  report := ⟨3337358418943, ⟨#[
  0, 0, 0, 0, 0, 0, 517906776865, 0, 654825571105, 714987619105, 0, 0,
  0, 0, 0, 0, 517906776850, 0, 654825571090, 714987619090, 0, 0, 0, 0,
  0, 0, 517906776595, 0, 654825570835, 714987618835, 0, 0, 0, 0, 0, 0,
  0, 0, 654825566740, 714987614740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 714090830215, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 709509801865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 32307036691, 36350280211, 40138850835, 44686459411, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36862825575,
  40889357415, 44630676871, 0, 0, 0, 0, 0, 0, 0, 0, 40049395320, 44344362616,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 44630676873, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2023047699, 2242265619,
  2557886995, 2792903187, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2234651751, 2503087207, 2771522663, 0, 0, 0, 0, 0, 0,
  0, 0, 2501985912, 2789417304, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2789417305
]⟩, 2, [2, 6, 7, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 94795953, 0, 0, 0, 0,
  0, 0, 0, 93877938, 0, 94795954, 0, 0, 0, 0, 0, 0,
  0, 93877939, 0, 94795955, 0, 0, 0, 0, 0, 0, 0, 93877940,
  0, 94795956, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  96044900, 0, 93877937, 93877938, 93877939, 93877940, 0, 0, 93879140, 0, 0, 0,
  0, 0, 0, 0, 0, 93879140, 0, 93894500, 92911460, 0, 94795953, 94795954,
  94795955, 94795956, 0, 0, 93894500, 0, 94078820, 95127396, 0, 0, 0, 0,
  96044900, 0, 92911460, 94078820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 95127396
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed42 : ShortBoxWitness where
  report := ⟨8903602476031, ⟨#[
  0, 0, 0, 0, 0, 0, 507681020065, 0, 641060993185, 0, 0, 0,
  0, 0, 0, 0, 507684424210, 0, 641080986130, 692657354290, 0, 0, 0, 0,
  0, 0, 0, 0, 641059161955, 692602898275, 0, 0, 0, 0, 0, 0,
  507650869780, 0, 640544115220, 692991779620, 0, 0, 0, 0, 0, 0, 507680762005, 0,
  0, 692600600725, 0, 0, 0, 0, 0, 0, 0, 0, 641076406390, 692616271990,
  0, 0, 0, 0, 0, 0, 0, 0, 655541674855, 724058641255, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 723537633625, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  32368763190, 0, 40971354678, 45253665078, 0, 0, 0, 0, 0, 0, 0, 0,
  40971281255, 45253530471, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45221093721, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023039286, 0, 2560705078, 2828345654, 0, 0, 0, 0,
  0, 0, 0, 0, 2504135527, 2828342119, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826318169
]⟩, 2, [5, 6, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 0, 57117361, 0, 0,
  0, 0, 0, 45512865, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 62290081, 0, 0, 0, 0, 0, 0, 0, 0, 0, 79067297,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 95844513, 0, 0,
  96044899, 0, 93877937, 45512865, 62290081, 79067297, 95844513, 0, 57374881, 0, 0, 0,
  0, 0, 0, 0, 0, 57374881, 0, 57129121, 0, 0, 0, 0,
  0, 0, 0, 0, 57129121, 0, 94078819, 57117601, 0, 0, 0, 0,
  96044899, 0, 0, 94078819, 0, 0, 57117361, 0, 0, 0, 0, 0,
  0, 57117601
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed43 : ShortBoxWitness where
  report := ⟨8903602488319, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 508308362290, 0, 641687229490, 0, 0, 0, 0, 0,
  0, 0, 508308362275, 0, 641687229475, 0, 0, 0, 0, 0, 0, 0,
  508308362020, 0, 641687229220, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 641076406390, 692616271990,
  0, 0, 0, 0, 0, 0, 0, 0, 655540561255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 692616259465, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 27792847380, 31769272612, 0, 40926261780, 45221229076, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  32381350486, 0, 40971285078, 43270903926, 0, 0, 0, 0, 0, 0, 0, 0,
  40971216231, 43288516999, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43270891401, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737052692, 2023043604, 0, 2557891092, 2828349972,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023830102, 0, 2560701014, 2703595638, 0, 0, 0, 0,
  0, 0, 0, 0, 2560697703, 2705532263, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2703583113
]⟩, 2, [3, 5, 6, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 90671537, 90671793, 0, 0,
  0, 0, 0, 45512865, 0, 0, 0, 90671794, 0, 0, 0, 0,
  0, 62290081, 0, 0, 0, 90671795, 0, 0, 0, 0, 0, 79067297,
  0, 0, 0, 90671796, 0, 0, 0, 0, 0, 95844513, 0, 0,
  0, 0, 93877937, 45512865, 62290081, 79067297, 95844513, 0, 90929313, 0, 0, 0,
  0, 0, 0, 0, 0, 90929313, 0, 90683553, 0, 93879201, 0, 0,
  0, 0, 0, 0, 90683553, 0, 0, 90672033, 90671537, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 90671793, 90671794, 90671795, 90671796, 0, 0,
  93879201, 90672033
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed44 : ShortBoxWitness where
  report := ⟨8972321952767, ⟨#[
  0, 0, 0, 0, 0, 0, 507684424225, 0, 641080986145, 696952321585, 0, 0,
  0, 0, 0, 0, 507679971490, 0, 641044215970, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 641043433315, 696881088355, 0, 0, 0, 0, 0, 0,
  507705336340, 0, 640864002580, 697286746900, 0, 0, 0, 0, 0, 0, 507679778965, 0,
  0, 696878790805, 0, 0, 0, 0, 0, 0, 0, 0, 641075423350, 696910190710,
  0, 0, 0, 0, 0, 0, 0, 0, 655558447975, 724058641255, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 723537633625, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  32368763190, 0, 40972402998, 45253665078, 0, 0, 0, 0, 0, 0, 0, 0,
  40972325735, 45253530471, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45221093721, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023039286, 0, 2560770358, 2828345654, 0, 0, 0, 0,
  0, 0, 0, 0, 2504135527, 2723418983, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826318169
]⟩, 2, [5, 6, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 0, 57117362, 0, 0, 0, 0,
  0, 62290082, 0, 0, 0, 0, 0, 0, 0, 0, 0, 79067298,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 95844514, 0, 0,
  96044899, 0, 93877937, 93877938, 62290082, 79067298, 95844514, 0, 57374882, 0, 0, 0,
  0, 0, 0, 0, 0, 57374882, 0, 57129122, 0, 0, 0, 0,
  0, 0, 0, 0, 57129122, 0, 94078819, 57117602, 0, 0, 0, 0,
  96044899, 0, 0, 94078819, 0, 0, 0, 57117362, 0, 0, 0, 0,
  0, 57117602
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed45 : ShortBoxWitness where
  report := ⟨8972321965055, ⟨#[
  0, 0, 0, 0, 0, 0, 508308366385, 0, 641687233585, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 508308366355, 0, 641687233555, 0, 0, 0, 0, 0, 0, 0,
  508308366100, 0, 641687233300, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 641075423350, 696910190710,
  0, 0, 0, 0, 0, 0, 0, 0, 655557334375, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 696910178185, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 27792847380, 31769272852, 0, 40926261780, 45221229076, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  32382398806, 0, 40972333398, 43538290806, 0, 0, 0, 0, 0, 0, 0, 0,
  40972260711, 43556886919, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43538278281, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737052692, 2023043604, 0, 2557891092, 2828349972,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023895382, 0, 2560766294, 2719324278, 0, 0, 0, 0,
  0, 0, 0, 0, 2560759143, 2722305383, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719311753
]⟩, 2, [3, 5, 6, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 0, 90671793, 0, 0,
  0, 0, 0, 93877938, 0, 0, 90671538, 90671794, 0, 0, 0, 0,
  0, 62290082, 0, 0, 0, 90671795, 0, 0, 0, 0, 0, 79067298,
  0, 0, 0, 90671796, 0, 0, 0, 0, 0, 95844514, 0, 0,
  0, 0, 93877937, 93877938, 62290082, 79067298, 95844514, 0, 90929314, 0, 0, 0,
  0, 0, 0, 0, 0, 90929314, 0, 90683554, 0, 93879202, 0, 0,
  0, 0, 0, 0, 90683554, 0, 0, 90672034, 0, 90671538, 0, 0,
  0, 0, 0, 0, 0, 0, 90671793, 90671794, 90671795, 90671796, 0, 0,
  93879202, 90672034
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed46 : ShortBoxWitness where
  report := ⟨9109760906239, ⟨#[
  0, 0, 0, 0, 0, 0, 507788219425, 0, 0, 701816722465, 0, 0,
  0, 0, 0, 0, 507788219410, 0, 0, 701816722450, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  507788218900, 0, 0, 701816721940, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 641058711670, 701188380790,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 724058641255, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 723537633625, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 27792847380, 31736763668, 0, 40926138900, 45221106196, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  32368763190, 0, 40031725686, 45253665078, 0, 0, 0, 0, 0, 0, 0, 0,
  40066169479, 45253530471, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45221093721, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737110036, 2023043604, 0, 2557882900, 2828349972,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023039286, 0, 2501093494, 2828345654, 0, 0, 0, 0,
  0, 0, 0, 0, 2504135527, 2828342119, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826318169
]⟩, 2, [3, 5, 6, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 57117105, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 57117106, 0, 0, 0, 0, 0,
  0, 93877939, 0, 0, 0, 0, 0, 0, 0, 0, 0, 79067299,
  0, 0, 79267683, 0, 0, 0, 0, 0, 0, 95844515, 0, 0,
  96044899, 96110435, 93877937, 93877938, 93877939, 79067299, 95844515, 0, 93879139, 0, 0, 0,
  0, 0, 0, 0, 0, 93879139, 0, 93894499, 94075043, 0, 0, 0,
  0, 0, 0, 0, 93894499, 0, 94078819, 0, 57117105, 57117106, 0, 79267683,
  96044899, 0, 94075043, 94078819, 0, 0, 0, 0, 0, 0, 96110435
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed47 : ShortBoxWitness where
  report := ⟨9109760918527, ⟨#[
  0, 0, 0, 0, 0, 0, 508308370465, 0, 641687237665, 0, 0, 0,
  0, 0, 0, 0, 508308370450, 0, 641687237650, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  508308369940, 0, 641687237140, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 641058711670, 701188380790,
  0, 0, 0, 0, 0, 0, 0, 0, 655574046055, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 701188368265, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 27792847380, 31769273108, 0, 40926261780, 45221229076, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  32383443286, 0, 40973377878, 43789949046, 0, 0, 0, 0, 0, 0, 0, 0,
  40973243751, 43824273799, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43789936521, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737110036, 2023043604, 0, 2560840212, 2828349972,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023956822, 0, 2560827734, 2736101494, 0, 0, 0, 0,
  0, 0, 0, 0, 2560824679, 2739017063, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736088969
]⟩, 2, [3, 5, 6, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 0, 90671793, 0, 0,
  0, 0, 0, 93877938, 0, 0, 0, 90671794, 0, 0, 0, 0,
  0, 93877939, 0, 0, 90671539, 90671795, 0, 0, 0, 0, 0, 79067299,
  0, 0, 0, 90671796, 0, 0, 0, 0, 0, 95844515, 0, 0,
  0, 0, 93877937, 93877938, 93877939, 79067299, 95844515, 0, 90929315, 0, 0, 0,
  0, 0, 0, 0, 0, 90929315, 0, 90683555, 0, 93879203, 0, 0,
  0, 0, 0, 0, 90683555, 0, 0, 90672035, 0, 0, 90671539, 0,
  0, 0, 0, 0, 0, 0, 90671793, 90671794, 90671795, 90671796, 0, 0,
  93879203, 90672035
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed48 : ShortBoxWitness where
  report := ⟨9384638813183, ⟨#[
  0, 0, 0, 0, 0, 0, 507705336865, 0, 641200513825, 705876681505, 0, 0,
  0, 0, 0, 0, 507705336850, 0, 641200513810, 705876681490, 0, 0, 0, 0,
  0, 0, 0, 0, 640508659555, 704934152035, 0, 0, 0, 0, 0, 0,
  507646417060, 0, 640507345060, 0, 0, 0, 0, 0, 0, 0, 507646355605, 0,
  0, 704931854485, 0, 0, 0, 0, 0, 0, 0, 0, 640790341750, 705214912630,
  0, 0, 0, 0, 0, 0, 0, 0, 655591871335, 724058641255, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 723537633625, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  32368763190, 0, 40974491958, 45253665078, 0, 0, 0, 0, 0, 0, 0, 0,
  40974291815, 45253530471, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45221093721, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2024022326, 0, 2560893238, 2828345654, 0, 0, 0, 0,
  0, 0, 0, 0, 2504135527, 2756842343, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826318169
]⟩, 2, [5, 6, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93877939, 0, 0, 0, 0, 0, 0, 0, 0, 0, 93877940,
  0, 0, 0, 79333219, 0, 0, 0, 0, 0, 95844516, 0, 0,
  96044899, 0, 93877937, 93877938, 93877939, 93877940, 95844516, 0, 93879139, 0, 0, 0,
  0, 0, 0, 0, 0, 93879139, 0, 93894499, 0, 0, 0, 0,
  0, 0, 0, 0, 93894499, 0, 94078819, 78350179, 0, 0, 0, 0,
  96044899, 0, 0, 94078819, 0, 0, 0, 0, 0, 79333219, 0, 0,
  0, 78350179
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed49 : ShortBoxWitness where
  report := ⟨9384638825471, ⟨#[
  0, 0, 0, 0, 0, 0, 508308374305, 0, 641687241505, 0, 0, 0,
  0, 0, 0, 0, 508308374290, 0, 641687241490, 0, 0, 0, 0, 0,
  0, 0, 508308374035, 0, 641687241235, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 640790341750, 705214912630,
  0, 0, 0, 0, 0, 0, 0, 0, 655589774695, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 705214900105, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 27792851475, 31769273363, 0, 40926265875, 45221233171, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  32384426326, 0, 40974360918, 44058384502, 0, 0, 0, 0, 0, 0, 0, 0,
  40974292327, 44075932039, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 44058371977, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1737114131, 2023047699, 0,
  2560905747, 2828354067, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2024022358, 0, 2560893270, 2752878710, 0, 0, 0, 0,
  0, 0, 0, 0, 2560890215, 2754745703, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2752866185
]⟩, 2, [2, 5, 6, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 0, 90671793, 0, 0,
  0, 0, 0, 93877938, 0, 0, 0, 90671794, 0, 0, 0, 0,
  0, 93877939, 0, 0, 0, 90671795, 0, 0, 0, 0, 0, 93877940,
  0, 0, 90671540, 90671796, 0, 0, 0, 0, 0, 95844516, 0, 0,
  0, 0, 93877937, 93877938, 93877939, 93877940, 95844516, 0, 90929316, 0, 0, 0,
  0, 0, 0, 0, 0, 90929316, 0, 90683556, 0, 93879204, 0, 0,
  0, 0, 0, 0, 90683556, 0, 0, 90672036, 0, 0, 0, 90671540,
  0, 0, 0, 0, 0, 0, 90671793, 90671794, 90671795, 90671796, 0, 0,
  93879204, 90672036
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed50 : ShortBoxWitness where
  report := ⟨9934394627071, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 642776445985, 711227487265, 0, 0,
  0, 0, 0, 0, 0, 0, 642776445970, 711227487250, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 642776445460, 711227486740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 655607599975, 724058641255, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 723537633625, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 9757554225, 14621955105, 18681914145, 24032719905, 27792851745, 0, 0,
  40173527841, 44451717921, 0, 0, 14621955090, 18681914130, 24032719890, 27792851730, 0, 0, 40173527826, 44451717906,
  0, 0, 0, 17739384675, 0, 27792851475, 0, 0, 0, 0, 0, 0,
  0, 0, 24032719380, 27792847380, 0, 0, 40926138900, 45221106196, 0, 0, 0, 0,
  0, 0, 0, 0, 40926134805, 45221102101, 0, 0, 0, 0, 0, 0,
  32368763190, 0, 40975474998, 45253665078, 0, 0, 0, 0, 0, 0, 0, 36863873895,
  40975340391, 45253530471, 0, 0, 0, 0, 0, 0, 0, 0, 40066168440, 44361135736,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45221093721, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2560958774, 2828345654, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826318169
]⟩, 3, [5, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93877939, 0, 0, 0, 0, 0, 0, 0, 0, 0, 93877940,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  96044899, 96110435, 93877937, 93877938, 93877939, 93877940, 0, 0, 93879139, 0, 94935907, 93891427,
  0, 0, 0, 0, 0, 93879139, 0, 93894499, 0, 0, 0, 0,
  0, 0, 0, 0, 93894499, 0, 94078819, 95127395, 0, 0, 0, 0,
  96044899, 94935907, 0, 94078819, 0, 0, 0, 0, 0, 0, 96110435, 93891427,
  0, 95127395, 0, 0, 0, 0, 0, 0, 0, 0, 93879473, 57117873,
  0, 0, 0, 0, 0, 0, 0, 0, 93879474, 57117874, 0, 0,
  0, 0, 0, 0, 0, 0, 93879475, 0, 94936243, 93891763, 0, 0,
  0, 0, 0, 0, 93879476, 79464291, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 96241507, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93899619, 0, 0, 93879233, 93879234, 93879235, 93879236, 0, 0, 0, 0,
  0, 0, 57117633, 57117634, 0, 80447331, 97224547, 93895779, 0, 0, 0, 0,
  0, 0, 94936003, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93891523
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_seed51 : ShortBoxWitness where
  report := ⟨9932247155711, ⟨#[
  0, 0, 0, 0, 0, 0, 508325085985, 0, 0, 710406652705, 0, 0,
  0, 0, 0, 0, 508325085970, 0, 0, 710406652690, 0, 0, 0, 0,
  0, 0, 508325085715, 0, 0, 710406652435, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 636495439990, 709509814390,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 724040815975, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 723539665225, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 27793900051, 31770317843, 0, 40926265875, 45221233171, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  32367649110, 0, 39763421302, 45252550998, 0, 0, 0, 0, 0, 0, 0, 0,
  39780964999, 45252482407, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45221224777, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1737048595, 2024096275, 0,
  2560967187, 2828292627, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022973782, 0, 2484447350, 2828280150, 0, 0, 0, 0,
  0, 0, 0, 0, 2486310247, 2828277095, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826326345
]⟩, 2, [2, 5, 6, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 77100721, 0, 0, 90671537, 0, 0, 0,
  0, 0, 0, 77100722, 0, 0, 90671538, 0, 0, 0, 0, 0,
  0, 77100723, 0, 0, 90671539, 0, 0, 0, 0, 0, 0, 94926516,
  0, 0, 90671540, 90671796, 0, 0, 0, 0, 0, 95844500, 0, 0,
  0, 0, 77100721, 77100722, 77100723, 94926516, 95844500, 0, 90929300, 0, 0, 0,
  0, 0, 0, 0, 0, 90929300, 0, 90683540, 94927764, 0, 0, 0,
  0, 0, 0, 0, 90683540, 0, 90672020, 0, 90671537, 90671538, 90671539, 90671540,
  0, 0, 94927764, 90672020, 0, 0, 0, 0, 0, 90671796
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

def fiveEarLiftSeeds0 : Array ShortBoxWitness :=
  #[group4_seed0, group4_seed1, group4_seed2, group4_seed3, group4_seed4, group4_seed5, group4_seed6, group4_seed7, group4_seed8, group4_seed9, group4_seed10, group4_seed11, group4_seed12, group4_seed13, group4_seed14, group4_seed15, group4_seed16, group4_seed17, group4_seed18, group4_seed19, group4_seed20, group4_seed21, group4_seed22, group4_seed23, group4_seed24, group4_seed25, group4_seed26, group4_seed27, group4_seed28, group4_seed29, group4_seed30, group4_seed31, group4_seed32, group4_seed33, group4_seed34, group4_seed35, group4_seed36, group4_seed37, group4_seed38, group4_seed39, group4_seed40, group4_seed41, group4_seed42, group4_seed43, group4_seed44, group4_seed45, group4_seed46, group4_seed47, group4_seed48, group4_seed49, group4_seed50, group4_seed51]

end RamseyC11.CliqueProfiles
end

section
namespace RamseyC11.CliqueProfiles

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def group5_seed0 : ShortBoxWitness where
  report := ⟨11033906254847, ⟨#[
  0, 0, 0, 0, 0, 0, 509634495265, 0, 0, 714987619105, 0, 0,
  0, 0, 0, 0, 509634495250, 0, 0, 714987619090, 0, 0, 0, 0,
  0, 0, 509634494995, 0, 0, 714987618835, 0, 0, 0, 0, 0, 0,
  509634490900, 0, 0, 714987614740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 641058695815, 724058641255, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 723537633625, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 9757554225, 14621955105, 18681914145, 24032719905, 27792851745, 31852155681, 0,
  40926139425, 44686725921, 0, 0, 14621955090, 18681914130, 24032719890, 27792851730, 31852155666, 0, 40926139410, 44686725906,
  0, 0, 0, 17739384675, 0, 27792851475, 31852155411, 0, 0, 44686725651, 0, 0,
  0, 0, 24032719380, 27792847380, 32386535956, 0, 40926138900, 45221106196, 0, 0, 0, 0,
  0, 0, 32386531861, 0, 40926134805, 45221102101, 0, 0, 0, 0, 0, 0,
  32368763190, 0, 0, 45253665078, 0, 0, 0, 0, 0, 0, 0, 36863873895,
  40031709831, 45253530471, 0, 0, 0, 0, 0, 0, 0, 0, 40066168440, 44614948248,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45221093721, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2504135527, 2828342119, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2788434265
]⟩, 3, [6, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 57117105, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 57117106, 0, 0, 0, 0, 0,
  0, 93877939, 0, 0, 0, 0, 0, 0, 0, 0, 0, 93877940,
  0, 0, 79267683, 0, 0, 0, 0, 0, 0, 0, 95914595, 0,
  96044899, 96110435, 93877937, 93877938, 93877939, 93877940, 0, 0, 93879139, 0, 0, 93891427,
  0, 0, 0, 0, 95914595, 93879139, 0, 93894499, 0, 0, 0, 0,
  0, 0, 0, 0, 93894499, 0, 94078819, 93895267, 57117105, 57117106, 0, 79267683,
  96044899, 0, 0, 94078819, 0, 0, 0, 0, 0, 0, 96110435, 93891427,
  0, 93895267, 0, 0, 0, 0, 0, 0, 0, 0, 0, 57117873,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 57117874, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 79464291, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 96241507, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93899619, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 57117633, 57117634, 0, 80447331, 97224547, 93895779
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed1 : ShortBoxWitness where
  report := ⟨11031758783487, ⟨#[
  0, 0, 0, 0, 0, 0, 509634433825, 0, 0, 714987557665, 0, 0,
  0, 0, 0, 0, 509634433810, 0, 0, 714987557650, 0, 0, 0, 0,
  0, 0, 509634433555, 0, 0, 714987557395, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 509634425365, 0,
  0, 714987549205, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 636495424135, 724040815975, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 723539665225, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10040677425, 14335644705, 19737760545, 23211885345, 27792790305, 32386663201, 0,
  40926266145, 45221233441, 0, 0, 14335644690, 19737760530, 23211885330, 27792790290, 32386663186, 0, 40926266130, 45221233426,
  0, 0, 0, 19737760275, 23211885075, 27792790035, 32386662931, 0, 40926265875, 45221233171, 0, 0,
  0, 0, 0, 0, 32386658836, 0, 40926261780, 45221229076, 0, 0, 0, 0,
  0, 27792781845, 31852151317, 0, 0, 44686721557, 0, 0, 0, 0, 0, 0,
  32367649110, 0, 0, 45252550998, 0, 0, 0, 0, 0, 0, 0, 36846048615,
  39763405447, 45252482407, 0, 0, 0, 0, 0, 0, 0, 0, 39780963960, 44647453848,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45221224777, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2486310247, 2828277095, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790465865
]⟩, 3, [6, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 77100721, 0, 0, 90671537, 0, 0, 0,
  0, 0, 0, 77100722, 0, 0, 90671538, 0, 0, 0, 0, 0,
  0, 77100723, 0, 0, 90671539, 0, 0, 0, 0, 0, 0, 0,
  90867636, 0, 90671540, 90671796, 0, 0, 0, 0, 0, 95844500, 0, 0,
  0, 0, 77100721, 77100722, 77100723, 0, 95844500, 0, 90929300, 0, 0, 90941588,
  0, 0, 0, 90867636, 0, 90929300, 0, 90683540, 0, 0, 0, 0,
  0, 0, 0, 0, 90683540, 0, 90672020, 90880148, 90671537, 90671538, 90671539, 90671540,
  0, 0, 0, 90672020, 0, 0, 0, 0, 0, 90671796, 0, 90941588,
  0, 90880148, 0, 0, 0, 0, 0, 0, 0, 0, 0, 90672305,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 90672306, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 90672307, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 90672308, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 90949780, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 90672065, 90672066, 90672067, 90672068, 0, 91011220
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed2 : ShortBoxWitness where
  report := ⟨17631059911679, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 728120972065, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 728120972050, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 728120971795, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728120963605, 0, 0, 0, 0, 0, 0, 0, 0, 0, 727244163190,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 727244163175, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727244162680, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10091979825, 14386947105, 18916922145, 24032723745, 27792851745, 31819383585, 0,
  40926204705, 45507560225, 0, 0, 14386947090, 18916922130, 24032723730, 27792851730, 31819383570, 0, 40926204690, 45507560210,
  0, 0, 0, 18916921875, 24032723475, 27792851475, 31819383315, 0, 40926204435, 45507559955, 0, 0,
  0, 0, 0, 27792847380, 31819379220, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40926196245, 45506376213, 0, 0, 0, 0, 0, 0,
  32368697670, 0, 40049395830, 45451659382, 0, 0, 0, 0, 0, 0, 0, 36862825575,
  40049395815, 45452760167, 0, 0, 0, 0, 0, 0, 0, 0, 40049395320, 45452760168,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1754612243, 2023047699, 0,
  0, 2844148243, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023039302, 0, 0, 2840797510, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2840728679
]⟩, 3, [2, 5, 6, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 93874097, 0, 73894321, 0, 0, 0,
  0, 0, 0, 93877938, 93874098, 0, 73894322, 0, 0, 0, 0, 0,
  0, 93877939, 93874099, 0, 73894323, 0, 0, 0, 0, 0, 0, 93877940,
  93874100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  96044900, 0, 93877937, 93877938, 93877939, 93877940, 0, 0, 93879140, 0, 94070660, 0,
  93874097, 93874098, 93874099, 93874100, 0, 93879140, 0, 93894500, 94074980, 0, 0, 0,
  0, 0, 0, 0, 93894500, 0, 94078820, 0, 73894321, 73894322, 73894323, 0,
  96044900, 94070660, 94074980, 94078820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 73895089,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 73895090, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 73895091, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 96233348, 96237668, 96241508, 0, 0, 0, 0, 0, 0, 97216388, 0,
  0, 93899620, 0, 0, 0, 0, 0, 0, 97220708, 0, 0, 0,
  0, 0, 73894849, 73894850, 73894851, 0, 97224548, 93895780
]⟩
  edges := 19
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed3 : ShortBoxWitness where
  report := ⟨17631076688895, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 727333618465, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727333618450, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727333618195, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728120963605, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 728084124775, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727244162680, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10091979825, 14386947105, 18916922145, 24032723745, 27792851745, 31819383585, 0,
  40138851105, 45507560225, 0, 0, 14386947090, 18916922130, 24032723730, 27792851730, 31819383570, 0, 40138851090, 45507560210,
  0, 0, 0, 18916921875, 24032723475, 27792851475, 31819383315, 0, 40138850835, 45507559955, 0, 0,
  0, 0, 0, 27792847380, 31819379220, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40926196245, 45506376213, 0, 0, 0, 0, 0, 0,
  32368697670, 0, 0, 45505257798, 0, 0, 0, 0, 0, 0, 0, 36862825575,
  40889357415, 45452760167, 0, 0, 0, 0, 0, 0, 0, 0, 40049395320, 45452760168,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1736786451, 1988444691, 0,
  0, 2844082707, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2018713926, 0, 0, 2840797510, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2840728679
]⟩, 3, [2, 5, 6, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 93874097, 0, 73894321, 0, 0, 0,
  0, 0, 0, 93877938, 93874098, 0, 73894322, 0, 0, 0, 0, 0,
  0, 93877939, 93874099, 0, 73894323, 0, 0, 0, 0, 0, 0, 93877940,
  93874100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  96044900, 0, 93877937, 93877938, 93877939, 93877940, 0, 0, 93879140, 0, 0, 92908388,
  93874097, 93874098, 93874099, 93874100, 0, 93879140, 0, 93894500, 92911460, 0, 0, 0,
  0, 0, 0, 0, 93894500, 0, 94078820, 0, 73894321, 73894322, 73894323, 0,
  96044900, 0, 92911460, 94078820, 0, 0, 0, 0, 0, 0, 0, 92908388,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 73895089,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 73895090, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 73895091, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 92908724, 0, 0, 0, 0,
  0, 0, 96237668, 96241508, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93899620, 92916580, 0, 0, 0, 0, 0, 97220708, 0, 0, 0,
  0, 0, 73894849, 73894850, 73894851, 0, 97224548, 93895780, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 92912740, 0, 0, 0, 0, 0, 0,
  0, 92908484
]⟩
  edges := 23
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed4 : ShortBoxWitness where
  report := ⟨18180732101631, ⟨#[
  0, 0, 0, 0, 0, 444690879265, 0, 581509403425, 0, 728120972065, 0, 0,
  0, 0, 0, 444690879250, 0, 581509403410, 0, 728120972050, 0, 0, 0, 0,
  0, 444690878995, 0, 581509403155, 0, 728120971795, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444690870805, 0, 0,
  0, 728120963605, 0, 0, 0, 0, 0, 0, 0, 0, 0, 705214912630,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727244162680, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 27792851475, 32374018579, 36316992019, 0, 45507559955, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  32368697670, 36862825590, 0, 45452760182, 0, 0, 0, 0, 0, 0, 0, 36862825575,
  0, 45452760167, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45452760184,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1737052691, 2023047699, 2271498771,
  0, 2844213779, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023039302, 2303926598, 0, 2840797510, 0, 0, 0, 0,
  0, 0, 0, 2303926599, 0, 2840797511, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2840728696
]⟩, 2, [2, 5, 6, 7, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 78219185, 0, 73894321, 0, 0, 0,
  0, 0, 0, 0, 78219186, 0, 73894322, 0, 0, 0, 0, 0,
  0, 0, 78219187, 0, 73894323, 0, 0, 0, 0, 0, 0, 93877940,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 95914404, 0,
  96044900, 0, 0, 0, 0, 93877940, 0, 0, 93879140, 93894260, 0, 0,
  78219185, 78219186, 78219187, 0, 95914404, 93879140, 0, 93894500, 0, 94025572, 0, 0,
  0, 0, 0, 93894260, 93894500, 0, 94078820, 0, 73894321, 73894322, 73894323, 0,
  96044900, 0, 0, 94078820, 0, 0, 0, 0, 0, 0, 0, 0,
  94025572
]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed5 : ShortBoxWitness where
  report := ⟨18180765393919, ⟨#[
  0, 0, 0, 0, 0, 444623110945, 508057637665, 581509403425, 662607254305, 727333618465, 0, 0,
  0, 0, 0, 444623110930, 508057637650, 581509403410, 662607254290, 727333618450, 0, 0, 0, 0,
  0, 444623110675, 508057637395, 581509403155, 662607254035, 727333618195, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444690870805, 0, 0,
  0, 728120963605, 0, 0, 0, 0, 0, 0, 0, 0, 662551222390, 705214912630,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 728084124775, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727244162680, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10091979825, 14386947105, 18916922145, 24032723745, 27792851745, 32306250529, 36344337697,
  40138851105, 45507560225, 0, 0, 14386947090, 18916922130, 24032723730, 27792851730, 32306250514, 36344337682, 40138851090, 45507560210,
  0, 0, 0, 18916921875, 24032723475, 27792851475, 32306250259, 36344337683, 40138850835, 45507559955, 0, 0,
  0, 0, 0, 27792847380, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793179157, 32374010389, 0, 40926196245, 45507559957, 0, 0, 0, 0, 0, 0,
  32368697670, 0, 41408354422, 45505257798, 0, 0, 0, 0, 0, 0, 0, 36862825575,
  40889357415, 45452760167, 0, 0, 0, 0, 0, 0, 0, 0, 40049395320, 45451658872,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2234651751, 0, 2840728679, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2840675960
]⟩, 3, [6, 7, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 93877940,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 95914404, 0,
  96044900, 0, 0, 0, 0, 93877940, 0, 0, 93879140, 0, 0, 0,
  0, 0, 0, 0, 95914404, 93879140, 0, 93894500, 92911460, 0, 0, 0,
  0, 0, 0, 0, 93894500, 0, 94078820, 0, 0, 0, 0, 0,
  96044900, 0, 92911460, 94078820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 93879476, 0, 0, 92908724, 0, 0, 0, 0,
  0, 0, 0, 96241508, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93899620, 0, 0, 0, 0, 0, 93879236, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 97224548, 93895780, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 92912804, 0, 0,
  0, 92908484, 0, 0, 0, 0, 92916644
]⟩
  edges := 19
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed6 : ShortBoxWitness where
  report := ⟨19829999277055, ⟨#[
  0, 0, 0, 0, 0, 0, 517986276385, 581608751905, 0, 714987619105, 0, 0,
  0, 0, 0, 0, 517986276370, 581608751890, 0, 714987619090, 0, 0, 0, 0,
  0, 0, 0, 581608751635, 0, 714987618835, 0, 0, 0, 0, 0, 0,
  517986275860, 581608747540, 0, 714987614740, 0, 0, 0, 0, 0, 0, 517986271765, 0,
  0, 728120902165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 713839171975, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727260935800, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 9757554225, 14621955105, 18681914145, 24032719905, 27792851745, 31852938017, 36350546721,
  40926139425, 44686725921, 0, 0, 14621955090, 18681914130, 24032719890, 27792851730, 31852938002, 36350546706, 40926139410, 44686725906,
  0, 0, 0, 17739384675, 0, 27792851475, 31852937747, 36350546451, 0, 44686725651, 0, 0,
  0, 0, 24032719380, 27792847380, 31852933652, 36949938708, 40926138900, 45507555860, 0, 0, 0, 0,
  0, 0, 32374141461, 36949934613, 40926134805, 45507555861, 0, 0, 0, 0, 0, 0,
  32368763190, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36863873895,
  0, 45453808487, 0, 0, 0, 0, 0, 0, 0, 0, 40066168440, 45451654776,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2303857511, 0, 2840728423, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2840671864
]⟩, 3, [6, 7, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 57117105, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 57117106, 0, 0, 0, 0, 0,
  0, 93877939, 94005171, 0, 0, 0, 0, 0, 0, 0, 0, 93877940,
  0, 0, 79267683, 0, 0, 0, 0, 0, 0, 0, 0, 95984227,
  96044899, 0, 93877937, 93877938, 93877939, 93877940, 0, 0, 93879139, 0, 0, 0,
  0, 0, 94005171, 0, 0, 93879139, 0, 93894499, 0, 0, 0, 0,
  0, 0, 95984227, 0, 93894499, 0, 94078819, 0, 57117105, 57117106, 0, 79267683,
  96044899, 0, 0, 94078819, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93899619, 0, 94030691, 0, 0, 0, 0, 0, 0, 0, 0,
  94156643, 0, 0, 0, 0, 0, 0, 93895779, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 94095203, 0, 0, 94095971, 0, 0,
  0, 0, 0, 94026851, 0, 0, 94157411
]⟩
  edges := 31
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed7 : ShortBoxWitness where
  report := ⟨19827851805695, ⟨#[
  0, 0, 0, 0, 0, 0, 517986403105, 581608690465, 0, 728121033505, 0, 0,
  0, 0, 0, 0, 517986403090, 581608690450, 0, 728121033490, 0, 0, 0, 0,
  0, 0, 517986402835, 581608690195, 0, 728121033235, 0, 0, 0, 0, 0, 0,
  517986398740, 0, 0, 728121029140, 0, 0, 0, 0, 0, 0, 0, 581608682005,
  0, 714987549205, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 714359261575, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 726975731320, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10040677425, 14335644705, 19737760545, 23211885345, 27792790305, 31852876577, 36950065953,
  40926266145, 44686721825, 0, 0, 14335644690, 19737760530, 23211885330, 27792790290, 31852876562, 36950065938, 40926266130, 44686721810,
  0, 0, 0, 19737760275, 23211885075, 27792790035, 31852876307, 36950065683, 40926265875, 44686721555, 0, 0,
  0, 0, 0, 0, 32374149652, 36950061588, 40926261780, 45507564052, 0, 0, 0, 0,
  0, 27792781845, 31852868117, 36350542357, 0, 44686721557, 0, 0, 0, 0, 0, 0,
  32367649110, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36846048615,
  0, 45435983207, 0, 0, 0, 0, 0, 0, 0, 0, 39780963960, 45434885752,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2302809447, 0, 2839680359, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2839631480
]⟩, 3, [6, 7, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 77100721, 0, 0, 90671537, 0, 0, 0,
  0, 0, 0, 77100722, 0, 0, 90671538, 0, 0, 0, 0, 0,
  0, 77100723, 0, 0, 90671539, 0, 0, 0, 0, 0, 0, 0,
  0, 90871988, 90671540, 0, 0, 0, 0, 0, 0, 95844500, 95906452, 0,
  0, 0, 77100721, 77100722, 77100723, 0, 95844500, 0, 90929300, 0, 0, 0,
  0, 0, 0, 0, 95906452, 90929300, 0, 90683540, 0, 0, 0, 0,
  0, 90871988, 0, 0, 90683540, 0, 90672020, 0, 90671537, 90671538, 90671539, 90671540,
  0, 0, 0, 90672020, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 90949780, 0, 90950292, 0, 0, 0, 0, 0, 0, 0, 0,
  90684564, 0, 0, 0, 0, 0, 0, 91011220, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 90688404, 0, 0, 90885012, 0, 0,
  0, 0, 0, 91011732, 0, 0, 90881172
]⟩
  edges := 31
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed8 : ShortBoxWitness where
  report := ⟨107576560639, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 692619675490, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 692657354275, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 692388918820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 692616329365, 0, 0, 0, 0, 0, 0, 0, 0, 0, 692616271990,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 692616271975, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 692902324105, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10326987825, 14052521505, 18079053345, 24032715825, 27792851745, 31819383585, 0,
  40926073905, 0, 0, 0, 13981288290, 18007820130, 0, 27792851730, 31819383570, 0, 0, 43274307426,
  0, 0, 0, 18681913875, 24032715795, 27792851475, 31819383315, 0, 40926073875, 43311986211, 0, 0,
  0, 0, 24032715540, 27792847380, 31819379220, 0, 40926073620, 43311986212, 0, 0, 0, 0,
  0, 0, 0, 0, 40926069525, 43288520853, 0, 0, 0, 0, 0, 0,
  32368767270, 0, 0, 43270903926, 0, 0, 0, 0, 0, 0, 0, 36863939175,
  40067212935, 43270903911, 0, 0, 0, 0, 0, 0, 0, 0, 40067212920, 43306395256,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43306395273, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2303922791, 2504200807, 2706649703, 0, 0, 0, 0, 0, 0,
  0, 0, 2504200808, 2706649704, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2705532553
]⟩, 3, [6, 7, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 93874097, 0, 40339889, 0, 0, 0,
  0, 0, 0, 93877938, 93874098, 0, 0, 0, 0, 0, 0, 0,
  0, 93877939, 93874099, 0, 62490466, 0, 0, 0, 0, 0, 0, 93877940,
  93874100, 0, 79267682, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  96044898, 0, 93877937, 93877938, 93877939, 93877940, 0, 0, 93879138, 0, 0, 0,
  93874097, 93874098, 93874099, 93874100, 0, 93879138, 0, 93894498, 94074978, 0, 0, 0,
  0, 0, 0, 0, 93894498, 0, 94078818, 40340385, 40339889, 0, 62490466, 79267682,
  96044898, 0, 94074978, 94078818, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 40340385, 0, 0, 0, 0, 0, 0, 0, 0, 0, 40340657,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 62687074, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 79464290, 0, 0, 0, 0, 0, 0,
  0, 0, 96237666, 96241506, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93899618, 0, 0, 0, 0, 0, 0, 97220706, 0, 0, 0,
  0, 0, 40340417, 0, 63670114, 80447330, 97224546, 93895778
]⟩
  edges := 23
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed9 : ShortBoxWitness where
  report := ⟨244948405247, ⟨#[
  0, 0, 224840344225, 289264853665, 0, 444685628065, 0, 0, 0, 697521755185, 0, 0,
  0, 0, 0, 444685627810, 0, 0, 0, 692619675490, 0, 0, 0, 298910624275,
  384523477315, 444685625875, 0, 0, 654817498435, 697521755155, 0, 0, 0, 0, 384523477300, 444685560340,
  0, 0, 654817498420, 697521754900, 0, 0, 0, 0, 0, 0, 0, 0,
  654817498165, 692616329365, 0, 0, 0, 0, 0, 0, 517900278310, 0, 0, 696910190710,
  0, 0, 0, 0, 0, 0, 0, 589823058535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 641075914360, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 692902324105, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 18681913875, 24032715795, 0, 0, 0, 40926073875, 43595109651, 0, 0,
  0, 0, 24032715540, 0, 0, 0, 40926073620, 43595109652, 0, 0, 0, 0,
  0, 0, 0, 0, 40926069525, 43270961301, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43288520585, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1167619619, 1502044691, 0, 0, 0,
  2557879315, 2724694355, 0, 0, 0, 0, 1502044692, 0, 0, 0, 2557879060, 2724694356,
  0, 0, 0, 0, 0, 0, 0, 0, 2557879061, 2703653013, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2704435081
]⟩, 2, [2, 3, 4, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 40339889, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879201, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40340385, 40339889, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879201, 40340385
]⟩
  edges := 19
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed10 : ShortBoxWitness where
  report := ⟨382387358719, ⟨#[
  0, 165231805345, 0, 298910622625, 384523453345, 444685624225, 0, 0, 654817182625, 701247288865, 0, 0,
  249449514850, 290469807970, 0, 444685629970, 0, 0, 0, 701176055650, 0, 0, 0, 298910622115,
  384523452835, 444685623715, 0, 0, 654817182115, 692657354275, 0, 0, 0, 0, 384523450900, 444685498900,
  0, 0, 654817180180, 701581713940, 0, 0, 0, 0, 0, 0, 0, 0,
  654817114645, 701172709525, 0, 0, 0, 0, 0, 0, 517900312870, 0, 0, 701188380790,
  0, 0, 0, 0, 0, 0, 0, 589823611495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 641084761720, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 701490161545, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10326987825, 14052521505, 18079053345, 24032715825, 27792851745, 32368763809, 36341892001,
  40926073905, 43848857121, 0, 0, 13981288290, 18007820130, 0, 27792851730, 32368769554, 0, 0, 43777623906,
  0, 0, 0, 18681913875, 24032715795, 27792851475, 32368763299, 36341891491, 40926073875, 43311986211, 0, 0,
  0, 0, 24032715540, 27792847380, 32368638484, 36341889556, 40926073620, 43311986212, 0, 0, 0, 0,
  0, 0, 0, 36341824021, 40926069525, 43774277781, 0, 0, 0, 0, 0, 0,
  32368767270, 36863975718, 0, 43789949046, 0, 0, 0, 0, 0, 0, 0, 36863939175,
  40067797607, 43824273799, 0, 0, 0, 0, 0, 0, 0, 0, 40067212920, 43843135096,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43823294345, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1167619619
]⟩, 3, [2, 3]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879201, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40340385, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879201, 40340385
]⟩
  edges := 25
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed11 : ShortBoxWitness where
  report := ⟨451106835455, ⟨#[
  0, 0, 249753539905, 298910624305, 384523477825, 444685629985, 0, 0, 654817506625, 701247288865, 0, 0,
  0, 0, 0, 444685620130, 0, 0, 0, 701176055650, 0, 0, 0, 280674919075,
  0, 444685619875, 0, 0, 0, 697521755155, 0, 0, 0, 0, 384523477780, 444685591060,
  0, 0, 654817506580, 701581713940, 0, 0, 0, 0, 0, 0, 0, 0,
  654817506325, 701172709525, 0, 0, 0, 0, 0, 0, 517900155430, 0, 0, 701188380790,
  0, 0, 0, 0, 0, 0, 0, 589821092455, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 641044457080, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 701490161545, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 18079053345, 24032715825, 0, 0, 0,
  40926073905, 43848857121, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 24032715540, 0, 0, 0, 40926073620, 43595109652, 0, 0, 0, 0,
  0, 0, 0, 0, 40926069525, 43774277781, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43823294345, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1167619617,
  1502044721, 0, 0, 0, 2557879345, 2724694353, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1502044692, 0, 0, 0, 2557879060, 2724694356,
  0, 0, 0, 0, 0, 0, 0, 0, 2557879061, 2737207445, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩, 2, [0, 3, 4, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 62490466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879202, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 61572962, 0, 0, 62490466, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879202, 61572962
]⟩
  edges := 19
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed12 : ShortBoxWitness where
  report := ⟨657265265663, ⟨#[
  0, 165231801505, 230191146145, 0, 384523449505, 444685558945, 0, 0, 654817178785, 705273820705, 0, 0,
  226045298530, 318152214370, 0, 444685568530, 0, 0, 0, 705202587490, 0, 0, 0, 318189893155,
  384523454995, 444685502995, 0, 0, 654817184275, 705876681235, 0, 0, 0, 0, 384523448740, 444685558180,
  0, 0, 654817178020, 692388918820, 0, 0, 0, 0, 0, 0, 0, 0,
  654817053205, 705199241365, 0, 0, 0, 0, 0, 0, 517899329830, 0, 0, 705214912630,
  0, 0, 0, 0, 0, 0, 0, 589807882855, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 640833103480, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 705768351625, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10326987825, 14052521505, 18079053345, 24032715825, 27792851745, 32368698529, 36341888161,
  40926073905, 44117292577, 0, 0, 13981288290, 18007820130, 0, 27792851730, 32368708114, 0, 0, 44046059362,
  0, 0, 0, 18681913875, 24032715795, 27792851475, 32368642579, 36341893651, 40926073875, 43311986211, 0, 0,
  0, 0, 24032715540, 27792847380, 32368697764, 36341887396, 40926073620, 43311986212, 0, 0, 0, 0,
  0, 0, 0, 36341762581, 40926069525, 44042713237, 0, 0, 0, 0, 0, 0,
  32368767270, 36862992678, 0, 44058384502, 0, 0, 0, 0, 0, 0, 0, 36863939175,
  40052068967, 44075932039, 0, 0, 0, 0, 0, 0, 0, 0, 40067212920, 44110521976,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 44074952585, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1167619619
]⟩, 3, [2, 3]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879201, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40340385, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879201, 40340385
]⟩
  edges := 25
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed13 : ShortBoxWitness where
  report := ⟨725984742399, ⟨#[
  0, 0, 230191147585, 318473016625, 384523478065, 444685568545, 0, 0, 654817510705, 705273820705, 0, 0,
  0, 0, 0, 444685554850, 0, 0, 0, 705202587490, 0, 0, 0, 318473016595,
  384523478035, 444685656595, 0, 0, 654817510675, 705876681235, 0, 0, 0, 0, 0, 444685554340,
  0, 0, 0, 697521754900, 0, 0, 0, 0, 0, 0, 0, 0,
  654817510165, 705199241365, 0, 0, 0, 0, 0, 0, 517899110950, 0, 0, 705214912630,
  0, 0, 0, 0, 0, 0, 0, 589804380775, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 640777070200, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 705768351625, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 14052521505, 0, 24032715825, 0, 0, 0,
  40926073905, 44117292577, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 24032715795, 0, 0, 0, 40926073875, 43595109651, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40926069525, 44042713237, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 44074952585, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 899184161, 0,
  1502044721, 0, 0, 0, 2557879345, 2724694353, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1502044691, 0, 0, 0,
  2557879315, 2724694355, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2557879061, 2753984661, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2752669577
]⟩, 2, [0, 2, 4, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 79267682, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879202, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 78350178, 0, 0, 0, 79267682,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879202, 78350178
]⟩
  edges := 19
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed14 : ShortBoxWitness where
  report := ⟨863423695871, ⟨#[
  0, 165231807025, 250275722785, 318726764065, 384523455025, 444685656865, 0, 0, 654817184305, 705273820705, 0, 0,
  250204489570, 318655530850, 0, 444685656850, 0, 0, 0, 705202587490, 0, 0, 0, 0,
  384523441315, 444685489315, 0, 0, 654817170595, 705876681235, 0, 0, 0, 0, 384523441060, 444685489060,
  0, 0, 654817170340, 701581713940, 0, 0, 0, 0, 0, 0, 0, 0,
  654817141525, 705199241365, 0, 0, 0, 0, 0, 0, 517900742950, 0, 0, 705214912630,
  0, 0, 0, 0, 0, 0, 0, 589830492775, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 641194862200, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 705768351625, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10326987825, 14052521505, 18079053345, 24032715825, 27792851745, 32368796449, 36341893681,
  40926073905, 43848857121, 0, 0, 13981288290, 18007820130, 0, 27792851730, 32368796434, 0, 0, 43777623906,
  0, 0, 0, 18681913875, 24032715795, 27792851475, 32368628899, 36341879971, 40926073875, 44117292579, 0, 0,
  0, 0, 24032715540, 27792847380, 32368628644, 36341879716, 40926073620, 43848857124, 0, 0, 0, 0,
  0, 0, 0, 36341850901, 40926069525, 43774277781, 0, 0, 0, 0, 0, 0,
  32368767270, 36864405798, 0, 43789949046, 0, 0, 0, 0, 0, 0, 0, 36863939175,
  40074678887, 44075932039, 0, 0, 0, 0, 0, 0, 0, 0, 40067212920, 44110521976,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 44074952585, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1167619617
]⟩, 3, [0, 3]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879203, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 61572962, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879203, 61572962
]⟩
  edges := 25
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed15 : ShortBoxWitness where
  report := ⟨1207021079551, ⟨#[
  0, 0, 223983736225, 288408245665, 0, 0, 0, 0, 654817113505, 711227483185, 0, 0,
  223780374370, 288204883810, 0, 444686013490, 0, 0, 0, 692619675490, 0, 0, 0, 285204896275,
  0, 444686013475, 0, 0, 654817122835, 711227483155, 0, 0, 0, 0, 0, 444686013220,
  0, 0, 654817057300, 711227482900, 0, 0, 0, 0, 0, 0, 0, 0,
  654817112485, 692616329365, 0, 0, 0, 0, 0, 0, 517906449190, 0, 0, 692616271990,
  0, 0, 0, 0, 0, 0, 0, 589921792615, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 642655659640, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 709794883465, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 14052521505, 18079053345, 0, 0, 0, 0,
  40926073905, 44451717681, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 18681913875, 0, 0, 0, 0, 40926073875, 44451717651, 0, 0,
  0, 0, 0, 0, 0, 0, 40926073620, 44451717652, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 44343388041, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 899184161, 1167619617,
  0, 0, 0, 0, 2557879345, 2778232353, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1167619619, 0, 0, 0, 0,
  2557879315, 2778232355, 0, 0, 0, 0, 0, 0, 0, 0, 2557879060, 2778232356,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2769446793
]⟩, 2, [0, 2, 3, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 93877937, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879201, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40340385, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879201, 40340385
]⟩
  edges := 19
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed16 : ShortBoxWitness where
  report := ⟨1413179509759, ⟨#[
  0, 165231829825, 250610147905, 290541041185, 0, 444686021665, 0, 0, 654817122865, 701247288865, 0, 0,
  0, 280151820130, 0, 444686021650, 0, 0, 0, 701176055650, 0, 0, 0, 279818311075,
  0, 0, 0, 0, 654817105315, 711227483155, 0, 0, 0, 0, 0, 444686021140,
  0, 0, 654817207060, 701581713940, 0, 0, 0, 0, 0, 0, 0, 0,
  654817104805, 701172709525, 0, 0, 0, 0, 0, 0, 517906579750, 0, 0, 701188380790,
  0, 0, 0, 0, 0, 0, 0, 589923881575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 642689083000, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 709794883465, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 14052521505, 18079053345, 0, 0, 0, 0,
  40926073905, 43848857121, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 18681913875, 0, 0, 0, 0, 40926073875, 44451717651, 0, 0,
  0, 0, 0, 0, 0, 0, 40926073620, 44451717652, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 44343388041, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 899184161, 1167619617,
  0, 0, 0, 0, 2557879345, 2778232353, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1167619619, 0, 0, 0, 0,
  2557879315, 2778232355, 0, 0, 0, 0, 0, 0, 0, 0, 2557879060, 2778232356,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩, 2, [0, 2, 3, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93877939, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 93877939, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879203, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 61572962, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879203, 61572962
]⟩
  edges := 19
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed17 : ShortBoxWitness where
  report := ⟨1688057416703, ⟨#[
  0, 165231830065, 226116531745, 319329624625, 0, 444686025505, 0, 0, 654817207345, 705273820705, 0, 0,
  211700778850, 0, 0, 444686025490, 0, 0, 0, 705202587490, 0, 0, 0, 319329624595,
  0, 444686025235, 0, 0, 654817207315, 705876681235, 0, 0, 0, 0, 0, 0,
  0, 0, 654817039780, 711227482900, 0, 0, 0, 0, 0, 0, 0, 0,
  654817039525, 705199241365, 0, 0, 0, 0, 0, 0, 517906641190, 0, 0, 705214912630,
  0, 0, 0, 0, 0, 0, 0, 589924864615, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 642704811640, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 709794883465, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 14052521505, 18079053345, 0, 0, 0, 0,
  40926073905, 44117292577, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 18681913875, 0, 0, 0, 0, 40926073875, 44451717651, 0, 0,
  0, 0, 0, 0, 0, 0, 40926073620, 44451717652, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 44074952585, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 899184161, 1167619617,
  0, 0, 0, 0, 2557879345, 2778232353, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1167619619, 0, 0, 0, 0,
  2557879315, 2778232355, 0, 0, 0, 0, 0, 0, 0, 0, 2557879060, 2778232356,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2752669577
]⟩, 2, [0, 2, 3, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 93877940,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 93877940, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879204, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 78350178, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879204, 78350178
]⟩
  edges := 19
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed18 : ShortBoxWitness where
  report := ⟨8903602473983, ⟨#[
  0, 0, 0, 0, 0, 0, 507413633185, 0, 641076721825, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 641075939170, 692619675490, 0, 0, 0, 0,
  0, 0, 507415988755, 0, 641064208915, 692657354275, 0, 0, 0, 0, 0, 0,
  507399211540, 0, 640795773460, 692388918820, 0, 0, 0, 0, 0, 0, 507413375125, 0,
  0, 692616329365, 0, 0, 0, 0, 0, 0, 0, 0, 641076406390, 692616271990,
  0, 0, 0, 0, 0, 0, 0, 0, 655541678695, 724058706535, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 723536589145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  32368767270, 0, 40971354918, 45253669158, 0, 0, 0, 0, 0, 0, 0, 0,
  40971285095, 45253595751, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45221032281, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023043366, 0, 2560705318, 2828349734, 0, 0, 0, 0,
  0, 0, 0, 0, 2504200807, 2828341863, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826314073
]⟩, 2, [5, 6, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 0, 40340145, 0, 0,
  0, 0, 0, 45512865, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 62290081, 0, 0, 0, 0, 0, 0, 0, 0, 0, 79067297,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 95844513, 0, 0,
  96044898, 0, 93877937, 45512865, 62290081, 79067297, 95844513, 0, 40597665, 0, 0, 0,
  0, 0, 0, 0, 0, 40597665, 0, 40351905, 0, 0, 0, 0,
  0, 0, 0, 0, 40351905, 0, 94078818, 40340385, 0, 0, 0, 0,
  96044898, 0, 0, 94078818, 0, 0, 40340145, 0, 0, 0, 0, 0,
  0, 40340385
]⟩
  edges := 19
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed19 : ShortBoxWitness where
  report := ⟨8972321950719, ⟨#[
  0, 0, 0, 0, 0, 0, 507519783985, 0, 0, 697521755185, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 507519783955, 0, 0, 697521755155, 0, 0, 0, 0, 0, 0,
  507519783700, 0, 0, 697521754900, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 641075423350, 696910190710,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 724058706535, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 723536589145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 27792847380, 31719986452, 0, 40926073620, 45221040916, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  32368767270, 0, 40048437366, 45253669158, 0, 0, 0, 0, 0, 0, 0, 0,
  40067213959, 45253595751, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45221032281, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737052692, 2023043604, 0, 2557879060, 2828349972,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023043366, 0, 2501027958, 2828349734, 0, 0, 0, 0,
  0, 0, 0, 0, 2504200807, 2828341863, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826314073
]⟩, 2, [3, 5, 6, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 40339889, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 62290082, 0, 0, 62490466, 0, 0, 0, 0, 0, 0, 79067298,
  0, 0, 79267682, 0, 0, 0, 0, 0, 0, 95844514, 0, 0,
  96044898, 96110434, 93877937, 93877938, 62290082, 79067298, 95844514, 0, 93879138, 0, 0, 0,
  0, 0, 0, 0, 0, 93879138, 0, 93894498, 94075042, 0, 0, 0,
  0, 0, 0, 0, 93894498, 0, 94078818, 0, 40339889, 0, 62490466, 79267682,
  96044898, 0, 94075042, 94078818, 0, 0, 0, 0, 0, 0, 96110434
]⟩
  edges := 19
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed20 : ShortBoxWitness where
  report := ⟨9109760904191, ⟨#[
  0, 0, 0, 0, 0, 0, 507415988785, 0, 641085240865, 701247288865, 0, 0,
  0, 0, 0, 0, 0, 0, 641044481890, 701176055650, 0, 0, 0, 0,
  0, 0, 507411536035, 0, 641043167395, 0, 0, 0, 0, 0, 0, 0,
  507436901140, 0, 640932078100, 701581713940, 0, 0, 0, 0, 0, 0, 507411409045, 0,
  0, 701172709525, 0, 0, 0, 0, 0, 0, 0, 0, 641058711670, 701188380790,
  0, 0, 0, 0, 0, 0, 0, 0, 655575224935, 724058706535, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 723536589145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  32368767270, 0, 40973451558, 45253669158, 0, 0, 0, 0, 0, 0, 0, 0,
  40973374055, 45253595751, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45221032281, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023043366, 0, 2560835878, 2828349734, 0, 0, 0, 0,
  0, 0, 0, 0, 2504200807, 2740195943, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826314073
]⟩, 2, [5, 6, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93877939, 0, 0, 0, 62556002, 0, 0, 0, 0, 0, 79067299,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 95844515, 0, 0,
  96044898, 0, 93877937, 93877938, 93877939, 79067299, 95844515, 0, 93879138, 0, 0, 0,
  0, 0, 0, 0, 0, 93879138, 0, 93894498, 0, 0, 0, 0,
  0, 0, 0, 0, 93894498, 0, 94078818, 61572962, 0, 0, 0, 0,
  96044898, 0, 0, 94078818, 0, 0, 0, 0, 62556002, 0, 0, 0,
  0, 61572962
]⟩
  edges := 19
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed21 : ShortBoxWitness where
  report := ⟨9384638811135, ⟨#[
  0, 0, 0, 0, 0, 0, 507436901425, 0, 640833582625, 705273820705, 0, 0,
  0, 0, 0, 0, 0, 0, 640777095010, 705202587490, 0, 0, 0, 0,
  0, 0, 507436901395, 0, 641200513555, 705876681235, 0, 0, 0, 0, 0, 0,
  507394758820, 0, 640774731940, 0, 0, 0, 0, 0, 0, 0, 507394697365, 0,
  0, 705199241365, 0, 0, 0, 0, 0, 0, 0, 0, 640790341750, 705214912630,
  0, 0, 0, 0, 0, 0, 0, 0, 655591936615, 724058706535, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 723536589145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  32368767270, 0, 40974496038, 45253669158, 0, 0, 0, 0, 0, 0, 0, 0,
  40974357095, 45253595751, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45221032281, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2024026406, 0, 2560897318, 2828349734, 0, 0, 0, 0,
  0, 0, 0, 0, 2504200807, 2756907623, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826314073
]⟩, 2, [5, 6, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93877939, 0, 0, 0, 0, 0, 0, 0, 0, 0, 93877940,
  0, 0, 0, 79333218, 0, 0, 0, 0, 0, 95844516, 0, 0,
  96044898, 0, 93877937, 93877938, 93877939, 93877940, 95844516, 0, 93879138, 0, 0, 0,
  0, 0, 0, 0, 0, 93879138, 0, 93894498, 0, 0, 0, 0,
  0, 0, 0, 0, 93894498, 0, 94078818, 78350178, 0, 0, 0, 0,
  96044898, 0, 0, 94078818, 0, 0, 0, 0, 0, 79333218, 0, 0,
  0, 78350178
]⟩
  edges := 19
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed22 : ShortBoxWitness where
  report := ⟨9934394631167, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 642776449825, 711227491105, 0, 0,
  0, 0, 0, 0, 0, 0, 642776449810, 711227491090, 0, 0, 0, 0,
  0, 0, 0, 0, 642776449555, 711227490835, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 655606551655, 724057592935, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 723538616665, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10091979825, 14386947105, 18916922145, 24032723745, 27792851745, 0, 0,
  40926204705, 45221172001, 0, 0, 14386947090, 18916922130, 24032723730, 27792851730, 0, 0, 40926204690, 45221171986,
  0, 0, 0, 18916921875, 24032723475, 27792851475, 0, 0, 40926204435, 45221171731, 0, 0,
  0, 0, 0, 27792847380, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40926196245, 45221163541, 0, 0, 0, 0, 0, 0,
  32368697670, 0, 40975409478, 45253599558, 0, 0, 0, 0, 0, 0, 0, 36862825575,
  40975340647, 45253530727, 0, 0, 0, 0, 0, 0, 0, 0, 40049395320, 44344362616,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45221159257, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2303857767, 2503087207, 2771522663, 0, 0, 0, 0, 0, 0,
  0, 0, 2501985912, 2770421368, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826322265
]⟩, 3, [6, 7, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93877939, 0, 0, 0, 0, 0, 0, 0, 0, 0, 93877940,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  96044900, 96110436, 93877937, 93877938, 93877939, 93877940, 0, 0, 93879140, 0, 94935908, 93891428,
  0, 0, 0, 0, 0, 93879140, 0, 93894500, 0, 0, 0, 0,
  0, 0, 0, 0, 93894500, 0, 94078820, 95127396, 0, 0, 0, 0,
  96044900, 94935908, 0, 94078820, 0, 0, 0, 0, 0, 0, 96110436, 93891428,
  0, 95127396, 0, 0, 0, 0, 0, 0, 0, 0, 93879473, 73895089,
  0, 0, 0, 0, 0, 0, 0, 0, 93879474, 73895090, 0, 0,
  0, 0, 0, 0, 0, 0, 93879475, 73895091, 0, 0, 0, 0,
  0, 0, 0, 0, 93879476, 0, 94936244, 93891764, 0, 0, 0, 0,
  0, 0, 0, 96241508, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93899620, 0, 0, 93879233, 93879234, 93879235, 93879236, 0, 0, 0, 0,
  0, 0, 73894849, 73894850, 73894851, 0, 97224548, 93895780, 0, 0, 0, 0,
  0, 0, 0, 94936004, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93891524
]⟩
  edges := 22
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed23 : ShortBoxWitness where
  report := ⟨9934394627071, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 642776445985, 711227487265, 0, 0,
  0, 0, 0, 0, 0, 0, 642776445970, 711227487250, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 642776445460, 711227486740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 655607599975, 724058641255, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 723537633625, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 9757554225, 14621955105, 18681914145, 24032719905, 27792851745, 0, 0,
  40173527841, 44451717921, 0, 0, 14621955090, 18681914130, 24032719890, 27792851730, 0, 0, 40173527826, 44451717906,
  0, 0, 0, 17739384675, 0, 27792851475, 0, 0, 0, 0, 0, 0,
  0, 0, 24032719380, 27792847380, 0, 0, 40926138900, 45221106196, 0, 0, 0, 0,
  0, 0, 0, 0, 40926134805, 45221102101, 0, 0, 0, 0, 0, 0,
  32368763190, 0, 40975474998, 45253665078, 0, 0, 0, 0, 0, 0, 0, 36863873895,
  40975340391, 45253530471, 0, 0, 0, 0, 0, 0, 0, 0, 40066168440, 44361135736,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45221093721, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2303857511, 2504135527, 2772570983, 0, 0, 0, 0, 0, 0,
  0, 0, 2501981816, 2770417272, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826318169
]⟩, 3, [6, 7, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93877939, 0, 0, 0, 0, 0, 0, 0, 0, 0, 93877940,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  96044899, 96110435, 93877937, 93877938, 93877939, 93877940, 0, 0, 93879139, 0, 94935907, 93891427,
  0, 0, 0, 0, 0, 93879139, 0, 93894499, 0, 0, 0, 0,
  0, 0, 0, 0, 93894499, 0, 94078819, 95127395, 0, 0, 0, 0,
  96044899, 94935907, 0, 94078819, 0, 0, 0, 0, 0, 0, 96110435, 93891427,
  0, 95127395, 0, 0, 0, 0, 0, 0, 0, 0, 93879473, 57117873,
  0, 0, 0, 0, 0, 0, 0, 0, 93879474, 57117874, 0, 0,
  0, 0, 0, 0, 0, 0, 93879475, 0, 94936243, 93891763, 0, 0,
  0, 0, 0, 0, 93879476, 79464291, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 96241507, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93899619, 0, 0, 93879233, 93879234, 93879235, 93879236, 0, 0, 0, 0,
  0, 0, 57117633, 57117634, 0, 80447331, 97224547, 93895779, 0, 0, 0, 0,
  0, 0, 94936003, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93891523
]⟩
  edges := 22
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed24 : ShortBoxWitness where
  report := ⟨9934394625023, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 642776441905, 711227483185, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 642776441875, 711227483155, 0, 0, 0, 0, 0, 0,
  0, 0, 642776441620, 711227482900, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 655607665255, 724058706535, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 723536589145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10326987825, 14052521505, 18079053345, 24032715825, 27792851745, 0, 0,
  40173527601, 44451717681, 0, 0, 13981288290, 18007820130, 0, 27792851730, 0, 0, 0, 0,
  0, 0, 0, 18681913875, 24032715795, 27792851475, 0, 0, 40173527571, 44451717651, 0, 0,
  0, 0, 24032715540, 27792847380, 0, 0, 40173527572, 44451717652, 0, 0, 0, 0,
  0, 0, 0, 0, 40926069525, 45221036821, 0, 0, 0, 0, 0, 0,
  32368767270, 0, 40975479078, 45253669158, 0, 0, 0, 0, 0, 0, 0, 36863939175,
  40975405671, 45253595751, 0, 0, 0, 0, 0, 0, 0, 0, 40067212920, 44362180216,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45221032281, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2303922791, 2504200807, 2772636263, 0, 0, 0, 0, 0, 0,
  0, 0, 2503026296, 2771461752, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826314073
]⟩, 3, [6, 7, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93877939, 0, 0, 0, 0, 0, 0, 0, 0, 0, 93877940,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  96044898, 96110434, 93877937, 93877938, 93877939, 93877940, 0, 0, 93879138, 0, 94935906, 93891426,
  0, 0, 0, 0, 0, 93879138, 0, 93894498, 0, 0, 0, 0,
  0, 0, 0, 0, 93894498, 0, 94078818, 95127394, 0, 0, 0, 0,
  96044898, 94935906, 0, 94078818, 0, 0, 0, 0, 0, 0, 96110434, 93891426,
  0, 95127394, 0, 0, 0, 0, 0, 0, 0, 0, 93879473, 40340657,
  0, 0, 0, 0, 0, 0, 0, 0, 93879474, 0, 94936242, 93891762,
  0, 0, 0, 0, 0, 0, 93879475, 62687074, 0, 0, 0, 0,
  0, 0, 0, 0, 93879476, 79464290, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 96241506, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93899618, 0, 0, 93879233, 93879234, 93879235, 93879236, 0, 0, 0, 0,
  0, 0, 40340417, 0, 63670114, 80447330, 97224546, 93895778, 0, 0, 0, 0,
  0, 94936002, 0, 0, 0, 0, 0, 0, 0, 0, 0, 93891522
]⟩
  edges := 22
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed25 : ShortBoxWitness where
  report := ⟨11033906258943, ⟨#[
  0, 0, 0, 0, 0, 0, 509634495265, 0, 0, 714987619105, 0, 0,
  0, 0, 0, 0, 509634495250, 0, 0, 714987619090, 0, 0, 0, 0,
  0, 0, 509634494995, 0, 0, 714987618835, 0, 0, 0, 0, 0, 0,
  509634490900, 0, 0, 714987614740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 640790325895, 724057592935, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 723538616665, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10091979825, 14386947105, 18916922145, 24032723745, 27792851745, 32386601761, 0,
  40926204705, 45221172001, 0, 0, 14386947090, 18916922130, 24032723730, 27792851730, 32386601746, 0, 40926204690, 45221171986,
  0, 0, 0, 18916921875, 24032723475, 27792851475, 32386601491, 0, 40926204435, 45221171731, 0, 0,
  0, 0, 0, 27792847380, 31852155412, 0, 0, 44686725652, 0, 0, 0, 0,
  0, 0, 32386593301, 0, 40926196245, 45221163541, 0, 0, 0, 0, 0, 0,
  32368697670, 0, 0, 45253599558, 0, 0, 0, 0, 0, 0, 0, 36862825575,
  40031775367, 45253530727, 0, 0, 0, 0, 0, 0, 0, 0, 40049395320, 44630676888,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45221159257, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2303857767, 2503087207, 2828342375, 0, 0, 0, 0, 0, 0,
  0, 0, 2501985912, 2789348760, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2789417305
]⟩, 3, [6, 7, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 73894321, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 73894322, 0, 0, 0, 0, 0,
  0, 93877939, 0, 0, 73894323, 0, 0, 0, 0, 0, 0, 93877940,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 95914596, 0,
  96044900, 96110436, 93877937, 93877938, 93877939, 93877940, 0, 0, 93879140, 0, 0, 93891428,
  0, 0, 0, 0, 95914596, 93879140, 0, 93894500, 0, 0, 0, 0,
  0, 0, 0, 0, 93894500, 0, 94078820, 93895268, 73894321, 73894322, 73894323, 0,
  96044900, 0, 0, 94078820, 0, 0, 0, 0, 0, 0, 96110436, 93891428,
  0, 93895268, 0, 0, 0, 0, 0, 0, 0, 0, 0, 73895089,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 73895090, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 73895091, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 96241508, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93899620, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 73894849, 73894850, 73894851, 0, 97224548, 93895780
]⟩
  edges := 36
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed26 : ShortBoxWitness where
  report := ⟨11033906254847, ⟨#[
  0, 0, 0, 0, 0, 0, 509634495265, 0, 0, 714987619105, 0, 0,
  0, 0, 0, 0, 509634495250, 0, 0, 714987619090, 0, 0, 0, 0,
  0, 0, 509634494995, 0, 0, 714987618835, 0, 0, 0, 0, 0, 0,
  509634490900, 0, 0, 714987614740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 641058695815, 724058641255, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 723537633625, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 9757554225, 14621955105, 18681914145, 24032719905, 27792851745, 31852155681, 0,
  40926139425, 44686725921, 0, 0, 14621955090, 18681914130, 24032719890, 27792851730, 31852155666, 0, 40926139410, 44686725906,
  0, 0, 0, 17739384675, 0, 27792851475, 31852155411, 0, 0, 44686725651, 0, 0,
  0, 0, 24032719380, 27792847380, 32386535956, 0, 40926138900, 45221106196, 0, 0, 0, 0,
  0, 0, 32386531861, 0, 40926134805, 45221102101, 0, 0, 0, 0, 0, 0,
  32368763190, 0, 0, 45253665078, 0, 0, 0, 0, 0, 0, 0, 36863873895,
  40031709831, 45253530471, 0, 0, 0, 0, 0, 0, 0, 0, 40066168440, 44614948248,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45221093721, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2303857511, 2504135527, 2828342119, 0, 0, 0, 0, 0, 0,
  0, 0, 2501981816, 2788300184, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2788434265
]⟩, 3, [6, 7, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 57117105, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 57117106, 0, 0, 0, 0, 0,
  0, 93877939, 0, 0, 0, 0, 0, 0, 0, 0, 0, 93877940,
  0, 0, 79267683, 0, 0, 0, 0, 0, 0, 0, 95914595, 0,
  96044899, 96110435, 93877937, 93877938, 93877939, 93877940, 0, 0, 93879139, 0, 0, 93891427,
  0, 0, 0, 0, 95914595, 93879139, 0, 93894499, 0, 0, 0, 0,
  0, 0, 0, 0, 93894499, 0, 94078819, 93895267, 57117105, 57117106, 0, 79267683,
  96044899, 0, 0, 94078819, 0, 0, 0, 0, 0, 0, 96110435, 93891427,
  0, 93895267, 0, 0, 0, 0, 0, 0, 0, 0, 0, 57117873,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 57117874, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 79464291, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 96241507, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93899619, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 57117633, 57117634, 0, 80447331, 97224547, 93895779
]⟩
  edges := 36
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed27 : ShortBoxWitness where
  report := ⟨11033906252799, ⟨#[
  0, 0, 0, 0, 0, 0, 509634495265, 0, 0, 714987619105, 0, 0,
  0, 0, 0, 0, 509634495250, 0, 0, 714987619090, 0, 0, 0, 0,
  0, 0, 509634494995, 0, 0, 714987618835, 0, 0, 0, 0, 0, 0,
  509634490900, 0, 0, 714987614740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 641075407495, 724058706535, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 723536589145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10326987825, 14052521505, 18079053345, 24032715825, 27792851745, 31852155681, 0,
  40926073905, 44686725921, 0, 0, 13981288290, 18007820130, 0, 27792851730, 31852155666, 0, 0, 44686725906,
  0, 0, 0, 18681913875, 24032715795, 27792851475, 31852155411, 0, 40926073875, 44686725651, 0, 0,
  0, 0, 24032715540, 27792847380, 31852155412, 0, 40926073620, 44686725652, 0, 0, 0, 0,
  0, 0, 32386466581, 0, 40926069525, 45221036821, 0, 0, 0, 0, 0, 0,
  32368767270, 0, 0, 45253669158, 0, 0, 0, 0, 0, 0, 0, 36863939175,
  40048421511, 45253595751, 0, 0, 0, 0, 0, 0, 0, 0, 40067212920, 44598236568,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45221032281, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2303922791, 2504200807, 2828341863, 0, 0, 0, 0, 0, 0,
  0, 0, 2503026296, 2787317144, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826314073
]⟩, 3, [6, 7, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 40339889, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93877939, 0, 0, 62490466, 0, 0, 0, 0, 0, 0, 93877940,
  0, 0, 79267682, 0, 0, 0, 0, 0, 0, 0, 95914594, 0,
  96044898, 96110434, 93877937, 93877938, 93877939, 93877940, 0, 0, 93879138, 0, 0, 93891426,
  0, 0, 0, 0, 95914594, 93879138, 0, 93894498, 0, 0, 0, 0,
  0, 0, 0, 0, 93894498, 0, 94078818, 93895266, 40339889, 0, 62490466, 79267682,
  96044898, 0, 0, 94078818, 0, 0, 0, 0, 0, 0, 96110434, 93891426,
  0, 93895266, 0, 0, 0, 0, 0, 0, 0, 0, 0, 40340657,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 62687074, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 79464290, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 96241506, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93899618, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 40340417, 0, 63670114, 80447330, 97224546, 93895778
]⟩
  edges := 36
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed28 : ShortBoxWitness where
  report := ⟨11031758783487, ⟨#[
  0, 0, 0, 0, 0, 0, 509634433825, 0, 0, 714987557665, 0, 0,
  0, 0, 0, 0, 509634433810, 0, 0, 714987557650, 0, 0, 0, 0,
  0, 0, 509634433555, 0, 0, 714987557395, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 509634425365, 0,
  0, 714987549205, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 636495424135, 724040815975, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 723539665225, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10040677425, 14335644705, 19737760545, 23211885345, 27792790305, 32386663201, 0,
  40926266145, 45221233441, 0, 0, 14335644690, 19737760530, 23211885330, 27792790290, 32386663186, 0, 40926266130, 45221233426,
  0, 0, 0, 19737760275, 23211885075, 27792790035, 32386662931, 0, 40926265875, 45221233171, 0, 0,
  0, 0, 0, 0, 32386658836, 0, 40926261780, 45221229076, 0, 0, 0, 0,
  0, 27792781845, 31852151317, 0, 0, 44686721557, 0, 0, 0, 0, 0, 0,
  32367649110, 0, 0, 45252550998, 0, 0, 0, 0, 0, 0, 0, 36846048615,
  39763405447, 45252482407, 0, 0, 0, 0, 0, 0, 0, 0, 39780963960, 44647453848,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45221224777, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2302809447, 2486310247, 2828277095, 0, 0, 0, 0, 0, 0,
  0, 0, 2485212792, 2790397080, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790465865
]⟩, 3, [6, 7, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 77100721, 0, 0, 90671537, 0, 0, 0,
  0, 0, 0, 77100722, 0, 0, 90671538, 0, 0, 0, 0, 0,
  0, 77100723, 0, 0, 90671539, 0, 0, 0, 0, 0, 0, 0,
  90867636, 0, 90671540, 90671796, 0, 0, 0, 0, 0, 95844500, 0, 0,
  0, 0, 77100721, 77100722, 77100723, 0, 95844500, 0, 90929300, 0, 0, 90941588,
  0, 0, 0, 90867636, 0, 90929300, 0, 90683540, 0, 0, 0, 0,
  0, 0, 0, 0, 90683540, 0, 90672020, 90880148, 90671537, 90671538, 90671539, 90671540,
  0, 0, 0, 90672020, 0, 0, 0, 0, 0, 90671796, 0, 90941588,
  0, 90880148, 0, 0, 0, 0, 0, 0, 0, 0, 0, 90672305,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 90672306, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 90672307, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 90672308, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 90949780, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 90672065, 90672066, 90672067, 90672068, 0, 91011220
]⟩
  edges := 36
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed29 : ShortBoxWitness where
  report := ⟨17905854059519, ⟨#[
  0, 0, 0, 0, 0, 444690813985, 0, 581492626465, 0, 728120906785, 0, 0,
  0, 0, 0, 444690813970, 0, 581492626450, 0, 728120906770, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 444690813460,
  0, 581492625940, 0, 728120906260, 0, 0, 0, 0, 0, 444690809365, 0, 0,
  0, 728120902165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 701188380790,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727260935800, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 27792847380, 32373953044, 36300214804, 0, 45507555860, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  32368763190, 36863873910, 0, 45453808502, 0, 0, 0, 0, 0, 0, 0, 36863873895,
  0, 45453808487, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737052692, 2023043604, 2271433236, 0, 2844209684,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023039286, 2303992118, 0, 2840863030, 0, 0, 0, 0,
  0, 0, 0, 2303992119, 0, 2840863031, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2840728440
]⟩, 2, [3, 5, 6, 7, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 61441969, 0, 57117105, 0, 0, 0,
  0, 0, 0, 0, 61441970, 0, 57117106, 0, 0, 0, 0, 0,
  0, 93877939, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  79137187, 0, 79267683, 0, 0, 0, 0, 0, 0, 0, 95914403, 0,
  96044899, 0, 0, 0, 93877939, 0, 0, 0, 93879139, 93894259, 0, 0,
  61441969, 61441970, 0, 79137187, 95914403, 93879139, 0, 93894499, 0, 94025571, 0, 0,
  0, 0, 0, 93894259, 93894499, 0, 94078819, 0, 57117105, 57117106, 0, 79267683,
  96044899, 0, 0, 94078819, 0, 0, 0, 0, 0, 0, 0, 0,
  94025571
]⟩
  edges := 19
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed30 : ShortBoxWitness where
  report := ⟨18728340702207, ⟨#[
  0, 0, 0, 0, 0, 444690940705, 0, 581526176545, 0, 728121033505, 0, 0,
  0, 0, 0, 444690940690, 0, 581526176530, 0, 728121033490, 0, 0, 0, 0,
  0, 444690940435, 0, 581526176275, 0, 728121033235, 0, 0, 0, 0, 0, 444690936340,
  0, 0, 0, 728121029140, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 709509814390,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 726975731320, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 27238416915, 32374080019, 36333765139, 0, 45507494419, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  32367649110, 36846048630, 0, 45435983222, 0, 0, 0, 0, 0, 0, 0, 36846048615,
  0, 45435983207, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45435983224,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1737048595, 1974026771, 2271560211,
  0, 2844217875, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022973782, 2302878038, 0, 2839748950, 0, 0, 0, 0,
  0, 0, 0, 2302878039, 0, 2839748951, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2839680376
]⟩, 2, [2, 5, 6, 7, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 94996401, 0, 90671537, 0, 0, 0,
  0, 0, 0, 0, 94996402, 0, 90671538, 0, 0, 0, 0, 0,
  0, 0, 94996403, 0, 90671539, 0, 0, 0, 0, 0, 0, 0,
  94996404, 0, 90671540, 0, 0, 0, 0, 0, 0, 95844500, 0, 0,
  0, 0, 0, 0, 0, 0, 95844500, 0, 90929300, 91666580, 0, 0,
  94996401, 94996402, 94996403, 94996404, 0, 90929300, 0, 90683540, 0, 95123604, 0, 0,
  0, 0, 0, 91666580, 90683540, 0, 90672020, 0, 90671537, 90671538, 90671539, 90671540,
  0, 0, 0, 90672020, 0, 0, 0, 0, 0, 0, 0, 0,
  95123604
]⟩
  edges := 19
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed31 : ShortBoxWitness where
  report := ⟨19829999275007, ⟨#[
  0, 0, 0, 0, 0, 0, 517986210865, 581608751905, 0, 714987619105, 0, 0,
  0, 0, 0, 0, 0, 581608751890, 0, 714987619090, 0, 0, 0, 0,
  0, 0, 517986210835, 581608751635, 0, 714987618835, 0, 0, 0, 0, 0, 0,
  517986210580, 581608747540, 0, 714987614740, 0, 0, 0, 0, 0, 0, 517986206485, 0,
  0, 728120836885, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 713571785095, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727261980280, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 10326987825, 14052521505, 18079053345, 24032715825, 27792851745, 31852938017, 36350546721,
  40926073905, 44686725921, 0, 0, 13981288290, 18007820130, 0, 27792851730, 31852938002, 36350546706, 0, 44686725906,
  0, 0, 0, 18681913875, 24032715795, 27792851475, 31852937747, 36350546451, 40926073875, 44686725651, 0, 0,
  0, 0, 24032715540, 27792847380, 31852933652, 36350546452, 40926073620, 44686725652, 0, 0, 0, 0,
  0, 0, 32374137621, 36949869333, 40926069525, 45507552021, 0, 0, 0, 0, 0, 0,
  32368767270, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36863939175,
  0, 45453873767, 0, 0, 0, 0, 0, 0, 0, 0, 40067212920, 45452699256,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2303922791, 0, 2840793703, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2840667768
]⟩, 3, [6, 7, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 40339889, 0, 0, 0,
  0, 0, 0, 93877938, 94005170, 0, 0, 0, 0, 0, 0, 0,
  0, 93877939, 0, 0, 62490466, 0, 0, 0, 0, 0, 0, 93877940,
  0, 0, 79267682, 0, 0, 0, 0, 0, 0, 0, 0, 95984226,
  96044898, 0, 93877937, 93877938, 93877939, 93877940, 0, 0, 93879138, 0, 0, 0,
  0, 94005170, 0, 0, 0, 93879138, 0, 93894498, 0, 0, 0, 0,
  0, 0, 95984226, 0, 93894498, 0, 94078818, 0, 40339889, 0, 62490466, 79267682,
  96044898, 0, 0, 94078818, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93899618, 0, 94030690, 0, 0, 0, 0, 0, 0, 0, 0,
  94156642, 0, 0, 0, 0, 0, 0, 93895778, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 94095202, 0, 0, 94095970, 0, 0,
  0, 0, 0, 94026850, 0, 0, 94157410
]⟩
  edges := 31
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed32 : ShortBoxWitness where
  report := ⟨176296036351, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 696914642785, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 696952321555, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 696683886100, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 696910248085, 0, 0, 0, 0, 0, 0, 0, 0, 0, 696910190710,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 696910190695, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 697197225865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 9719875425, 13998065505, 18024597345, 0, 27792851745, 31819383585, 0,
  0, 43542742881, 0, 0, 14052521490, 18079053330, 24032711730, 27792851730, 31819383570, 0, 40926008370, 0,
  0, 0, 0, 17810617875, 24032711715, 27792851475, 31819383315, 0, 40926008355, 43580421651, 0, 0,
  0, 0, 24032711460, 27792847380, 31819379220, 0, 40926008100, 43580421652, 0, 0, 0, 0,
  0, 0, 0, 0, 40926004005, 43556890773, 0, 0, 0, 0, 0, 0,
  32368767510, 0, 0, 43538290806, 0, 0, 0, 0, 0, 0, 0, 36863943015,
  40067274375, 43538290791, 0, 0, 0, 0, 0, 0, 0, 0, 40067274360, 43574826616,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43574826633, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2303926631, 2504204647, 2723426663, 0, 0, 0, 0, 0, 0,
  0, 0, 2504204648, 2723426664, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2722305673
]⟩, 3, [6, 7, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 93874097, 0, 0, 0, 0, 0,
  0, 0, 0, 93877938, 93874098, 0, 45713249, 0, 0, 0, 0, 0,
  0, 93877939, 93874099, 0, 62490465, 0, 0, 0, 0, 0, 0, 93877940,
  93874100, 0, 79267681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  96044897, 0, 93877937, 93877938, 93877939, 93877940, 0, 0, 93879137, 0, 0, 0,
  93874097, 93874098, 93874099, 93874100, 0, 93879137, 0, 93894497, 94074977, 0, 0, 0,
  0, 0, 0, 0, 93894497, 0, 94078817, 44795745, 0, 45713249, 62490465, 79267681,
  96044897, 0, 94074977, 94078817, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 44795745, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45909857, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 62687073, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 79464289, 0, 0, 0, 0, 0, 0,
  0, 0, 96237665, 96241505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93899617, 0, 0, 0, 0, 0, 0, 97220705, 0, 0, 0,
  0, 0, 0, 46892897, 63670113, 80447329, 97224545, 93895777
]⟩
  edges := 23
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed33 : ShortBoxWitness where
  report := ⟨244948404223, ⟨#[
  0, 0, 0, 0, 0, 444685628065, 0, 0, 0, 696914642785, 0, 0,
  224840343970, 289264853410, 0, 444685627810, 0, 0, 0, 693226787890, 0, 0, 0, 298910620195,
  384523412035, 444685625875, 0, 0, 654816453955, 696952321555, 0, 0, 0, 0, 384523412020, 444685560340,
  0, 0, 654816453940, 696683886100, 0, 0, 0, 0, 0, 0, 0, 0,
  654816453685, 696910248085, 0, 0, 0, 0, 0, 0, 517900282390, 0, 0, 696910190710,
  0, 0, 0, 0, 0, 0, 0, 589823123815, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 641076958840, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 697197225865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 17810617875, 24032711715, 0, 0, 0, 40926008355, 43580421651, 0, 0,
  0, 0, 24032711460, 0, 0, 0, 40926008100, 43580421652, 0, 0, 0, 0,
  0, 0, 0, 0, 40926004005, 43538348181, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43556890505, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1167619603, 1502044451, 0, 0, 0,
  2557875235, 2707917139, 0, 0, 0, 0, 1502044452, 0, 0, 0, 2557874980, 2707917140,
  0, 0, 0, 0, 0, 0, 0, 0, 2557874981, 2719381653, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721146761
]⟩, 2, [2, 3, 4, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45713249, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879201, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 44795745, 0, 45713249, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879201, 44795745
]⟩
  edges := 20
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed34 : ShortBoxWitness where
  report := ⟨382387357695, ⟨#[
  0, 0, 0, 0, 0, 444685624225, 0, 0, 0, 701192832865, 0, 0,
  249485104450, 298910620210, 384523412290, 444685629970, 0, 0, 654816458050, 701247288850, 0, 0, 0, 284969886115,
  0, 444685623715, 0, 0, 0, 693226787875, 0, 0, 0, 0, 384523412260, 444685498900,
  0, 0, 654816458020, 700710417940, 0, 0, 0, 0, 0, 0, 0, 0,
  654816457765, 701188438165, 0, 0, 0, 0, 0, 0, 517900220950, 0, 0, 701188380790,
  0, 0, 0, 0, 0, 0, 0, 589822140775, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 641061230200, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 701491144585, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18079053330, 24032711730, 0, 0, 0, 40926008370, 43848857106,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 24032711460, 0, 0, 0, 40926008100, 43848857108, 0, 0, 0, 0,
  0, 0, 0, 0, 40926004005, 43790006421, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43824277385, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1167619602, 1502044466, 0,
  0, 0, 2557875250, 2707917138, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1502044452, 0, 0, 0, 2557874980, 2707917140,
  0, 0, 0, 0, 0, 0, 0, 0, 2557874981, 2736158869, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩, 2, [1, 3, 4, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 62490465, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879201, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 61572961, 0, 0, 62490465, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879201, 61572961
]⟩
  edges := 20
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed35 : ShortBoxWitness where
  report := ⟨451106834431, ⟨#[
  0, 181266909025, 249717950305, 290486585185, 0, 444685629985, 0, 0, 0, 701192832865, 0, 0,
  0, 298910618530, 384523387810, 444685620130, 0, 0, 654816134050, 701247288850, 0, 0, 0, 298910618275,
  384523387555, 444685619875, 0, 0, 654816133795, 696952321555, 0, 0, 0, 0, 384523385380, 444685591060,
  0, 0, 654816131620, 700710417940, 0, 0, 0, 0, 0, 0, 0, 0,
  654816066085, 701188438165, 0, 0, 0, 0, 0, 0, 517900313110, 0, 0, 701188380790,
  0, 0, 0, 0, 0, 0, 0, 589823615335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 641084823160, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 701491144585, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 9719875425, 13998065505, 18024597345, 0, 27792851745, 32368769569, 0,
  0, 43794401121, 0, 0, 14052521490, 18079053330, 24032711730, 27792851730, 32368759714, 36340843426, 40926008370, 43848857106,
  0, 0, 0, 17810617875, 24032711715, 27792851475, 32368759459, 36340843171, 40926008355, 43580421651, 0, 0,
  0, 0, 24032711460, 27792847380, 32368730644, 36340840996, 40926008100, 43580421652, 0, 0, 0, 0,
  0, 0, 0, 36340775461, 40926004005, 43790006421, 0, 0, 0, 0, 0, 0,
  32368767510, 36863975958, 0, 43789949046, 0, 0, 0, 0, 0, 0, 0, 36863943015,
  40067801447, 43824273799, 0, 0, 0, 0, 0, 0, 0, 0, 40067274360, 43843196536,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43824277385, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1167619603
]⟩, 3, [2, 3]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879202, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 44795745, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879202, 44795745
]⟩
  edges := 25
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed36 : ShortBoxWitness where
  report := ⟨657265264639, ⟨#[
  0, 0, 0, 0, 0, 444685558945, 0, 0, 0, 705219364705, 0, 0,
  230191143490, 318204581170, 384523412530, 444685568530, 0, 0, 654816462130, 705273820690, 0, 0, 0, 318204581155,
  384523412515, 444685502995, 0, 0, 654816462115, 705005385235, 0, 0, 0, 0, 0, 444685558180,
  0, 0, 0, 693226787620, 0, 0, 0, 0, 0, 0, 0, 0,
  654816461605, 705214970005, 0, 0, 0, 0, 0, 0, 517899176470, 0, 0, 705214912630,
  0, 0, 0, 0, 0, 0, 0, 589805429095, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 640793843320, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 705769334665, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 14052521490, 0, 24032711730, 0, 0, 0, 40926008370, 44117292562,
  0, 0, 0, 0, 24032711715, 0, 0, 0, 40926008355, 44117292563, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40926004005, 44058441877, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 44075935625, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 899184146, 0, 1502044466, 0,
  0, 0, 2557875250, 2707917138, 0, 0, 0, 0, 1502044451, 0, 0, 0,
  2557875235, 2707917139, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2557874981, 2752936085, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2753652617
]⟩, 2, [1, 2, 4, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 79267681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879201, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 78350177, 0, 0, 0, 79267681,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879201, 78350177
]⟩
  edges := 20
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed37 : ShortBoxWitness where
  report := ⟨725984741375, ⟨#[
  0, 181518567265, 226062075745, 318420649825, 0, 444685568545, 0, 0, 0, 705219364705, 0, 0,
  230191142050, 0, 384523383970, 444685554850, 0, 0, 654816130210, 705273820690, 0, 0, 0, 318458328595,
  384523389475, 444685656595, 0, 0, 654816135715, 705005385235, 0, 0, 0, 0, 384523383460, 444685554340,
  0, 0, 654816129700, 696683886100, 0, 0, 0, 0, 0, 0, 0, 0,
  654816004645, 705214970005, 0, 0, 0, 0, 0, 0, 517899330070, 0, 0, 705214912630,
  0, 0, 0, 0, 0, 0, 0, 589807886695, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 640833164920, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 705769334665, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 9719875425, 13998065505, 18024597345, 0, 27792851745, 32368708129, 0,
  0, 44062836577, 0, 0, 14052521490, 18079053330, 24032711730, 27792851730, 32368694434, 36340839586, 40926008370, 44117292562,
  0, 0, 0, 17810617875, 24032711715, 27792851475, 32368796179, 36340845091, 40926008355, 43580421651, 0, 0,
  0, 0, 24032711460, 27792847380, 32368693924, 36340839076, 40926008100, 43580421652, 0, 0, 0, 0,
  0, 0, 0, 36340714021, 40926004005, 44058441877, 0, 0, 0, 0, 0, 0,
  32368767510, 36862992918, 0, 44058384502, 0, 0, 0, 0, 0, 0, 0, 36863943015,
  40052072807, 44075932039, 0, 0, 0, 0, 0, 0, 0, 0, 40067274360, 44110583416,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 44075935625, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1167619603
]⟩, 3, [2, 3]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879202, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 44795745, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879202, 44795745
]⟩
  edges := 25
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed38 : ShortBoxWitness where
  report := ⟨863423694847, ⟨#[
  0, 157359376225, 250221266785, 318672308065, 0, 444685656865, 0, 0, 0, 705219364705, 0, 0,
  250275722770, 318726764050, 384523389490, 444685656850, 0, 0, 654816135730, 705273820690, 0, 0, 0, 0,
  384523379875, 444685489315, 0, 0, 654816126115, 705005385235, 0, 0, 0, 0, 384523379620, 444685489060,
  0, 0, 654816125860, 700710417940, 0, 0, 0, 0, 0, 0, 0, 0,
  654816092965, 705214970005, 0, 0, 0, 0, 0, 0, 517900743190, 0, 0, 705214912630,
  0, 0, 0, 0, 0, 0, 0, 589830496615, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 641194923640, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 705769334665, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 9719875425, 13998065505, 18024597345, 0, 27792851745, 32368796449, 0,
  0, 43794401121, 0, 0, 14052521490, 18079053330, 24032711730, 27792851730, 32368796434, 36340845106, 40926008370, 43848857106,
  0, 0, 0, 17810617875, 24032711715, 27792851475, 32368628899, 36340835491, 40926008355, 44117292563, 0, 0,
  0, 0, 24032711460, 27792847380, 32368628644, 36340835236, 40926008100, 43848857108, 0, 0, 0, 0,
  0, 0, 0, 36340802341, 40926004005, 43790006421, 0, 0, 0, 0, 0, 0,
  32368767510, 36864406038, 0, 43789949046, 0, 0, 0, 0, 0, 0, 0, 36863943015,
  40074682727, 44075932039, 0, 0, 0, 0, 0, 0, 0, 0, 40067274360, 44110583416,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 44075935625, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1167619602
]⟩, 3, [1, 3]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879203, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 61572961, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879203, 61572961
]⟩
  edges := 25
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed39 : ShortBoxWitness where
  report := ⟨1273593072639, ⟨#[
  0, 0, 230357961025, 315804001585, 387192493105, 444684524065, 0, 0, 654817514545, 709552010785, 0, 0,
  0, 0, 0, 444684506530, 0, 0, 0, 709496506210, 0, 0, 0, 315804001555,
  387192493075, 444684673555, 0, 0, 654817514515, 709903213075, 0, 0, 0, 0, 0, 0,
  0, 0, 654817514260, 709494208660, 0, 0, 0, 0, 0, 444684505765, 0, 0,
  0, 697521750805, 0, 0, 0, 0, 0, 0, 517882337830, 0, 0, 709509814390,
  0, 0, 0, 0, 0, 0, 0, 589536010855, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 636483151480, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 709794883465, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 14304179745, 0, 22357243425, 0, 0, 0,
  40926073905, 44368950817, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 22708445715, 0, 0, 0, 40926073875, 43595109395, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40926069525, 43595109397, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 44343388041, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 882406945, 0,
  1419277857, 0, 0, 0, 2557879345, 2724694337, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1419277859, 0, 0, 0,
  2557879315, 2724694339, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2557879061, 2724694341, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2769446793
]⟩, 2, [0, 2, 4, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  96044898, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 77101986, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 95127394, 0, 0, 0, 0,
  96044898, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  77101986, 95127394
]⟩
  edges := 20
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed40 : ShortBoxWitness where
  report := ⟨1275740555263, ⟨#[
  0, 0, 224048809825, 288473319265, 0, 444686017585, 0, 0, 0, 696914642785, 0, 0,
  223715300770, 288139810210, 0, 0, 0, 0, 654816064930, 711227479090, 0, 0, 0, 286246073875,
  0, 444686017555, 0, 0, 654816074275, 696952321555, 0, 0, 0, 0, 0, 444686017300,
  0, 0, 654816008740, 696683886100, 0, 0, 0, 0, 0, 0, 0, 0,
  654816064165, 696910248085, 0, 0, 0, 0, 0, 0, 517906514710, 0, 0, 696910190710,
  0, 0, 0, 0, 0, 0, 0, 589922840935, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 642672432760, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 709795866505, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 14052521490, 18079053330, 0, 0, 0, 0, 40926008370, 44451717426,
  0, 0, 0, 17810617875, 0, 0, 0, 0, 40926008355, 43580421651, 0, 0,
  0, 0, 0, 0, 0, 0, 40926008100, 43580421652, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 44344371081, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 899184146, 1167619602, 0, 0,
  0, 0, 2557875250, 2778232338, 0, 0, 0, 1167619603, 0, 0, 0, 0,
  2557875235, 2778232339, 0, 0, 0, 0, 0, 0, 0, 0, 2557874980, 2778232340,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2770429833
]⟩, 2, [1, 2, 3, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879202, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 44795745, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879202, 44795745
]⟩
  edges := 20
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed41 : ShortBoxWitness where
  report := ⟨1413179508735, ⟨#[
  0, 155597768545, 0, 284446787425, 0, 444686021665, 0, 0, 0, 701192832865, 0, 0,
  250610147650, 290541041170, 0, 444686021650, 0, 0, 654816074290, 701247288850, 0, 0, 0, 283844842915,
  0, 0, 0, 0, 654816060835, 711227479075, 0, 0, 0, 0, 0, 444686021140,
  0, 0, 654816158500, 700710417940, 0, 0, 0, 0, 0, 0, 0, 0,
  654816060325, 701188438165, 0, 0, 0, 0, 0, 0, 517906579990, 0, 0, 701188380790,
  0, 0, 0, 0, 0, 0, 0, 589923885415, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 642689144440, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 709795866505, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 14052521490, 18079053330, 0, 0, 0, 0, 40926008370, 43848857106,
  0, 0, 0, 17810617875, 0, 0, 0, 0, 40926008355, 44451717411, 0, 0,
  0, 0, 0, 0, 0, 0, 40926008100, 43848857108, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 44344371081, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 899184146, 1167619602, 0, 0,
  0, 0, 2557875250, 2778232338, 0, 0, 0, 1167619603, 0, 0, 0, 0,
  2557875235, 2778232339, 0, 0, 0, 0, 0, 0, 0, 0, 2557874980, 2778232340,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩, 2, [1, 2, 3, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93877939, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 93877939, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879203, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 61572961, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879203, 61572961
]⟩
  edges := 20
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed42 : ShortBoxWitness where
  report := ⟨1688057415679, ⟨#[
  0, 151571236705, 215995746145, 0, 0, 444686025505, 0, 0, 0, 705219364705, 0, 0,
  226116531730, 319329624370, 0, 444686025490, 0, 0, 654816158770, 705273820690, 0, 0, 0, 319329624355,
  0, 444686025235, 0, 0, 654816158755, 705005385235, 0, 0, 0, 0, 0, 0,
  0, 0, 654815995300, 711227478820, 0, 0, 0, 0, 0, 0, 0, 0,
  654815995045, 705214970005, 0, 0, 0, 0, 0, 0, 517906641430, 0, 0, 705214912630,
  0, 0, 0, 0, 0, 0, 0, 589924868455, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 642704873080, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 709795866505, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 14052521490, 18079053330, 0, 0, 0, 0, 40926008370, 44117292562,
  0, 0, 0, 17810617875, 0, 0, 0, 0, 40926008355, 44117292563, 0, 0,
  0, 0, 0, 0, 0, 0, 40926008100, 44451717412, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 44075935625, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 899184146, 1167619602, 0, 0,
  0, 0, 2557875250, 2778232338, 0, 0, 0, 1167619603, 0, 0, 0, 0,
  2557875235, 2778232339, 0, 0, 0, 0, 0, 0, 0, 0, 2557874980, 2778232340,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2753652617
]⟩, 2, [1, 2, 3, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 93877940,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 93877940, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 93879204, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 78350177, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  93879204, 78350177
]⟩
  edges := 20
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed43 : ShortBoxWitness where
  report := ⟨8903602472959, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 507251348530, 0, 0, 693226787890, 0, 0, 0, 0,
  0, 0, 507251348515, 0, 0, 693226787875, 0, 0, 0, 0, 0, 0,
  507251348260, 0, 0, 693226787620, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 641076406390, 692616271990,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 724058710375, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 723535540825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 27792847380, 31703209252, 0, 40926008100, 45220975396, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  32368767510, 0, 40049420406, 45253669398, 0, 0, 0, 0, 0, 0, 0, 0,
  40067275399, 45253599591, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45220967001, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737052692, 2023043604, 0, 2557874980, 2828349972,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023043606, 0, 2502010998, 2828349974, 0, 0, 0, 0,
  0, 0, 0, 0, 2504204647, 2828345703, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826310233
]⟩, 2, [3, 5, 6, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 45512865, 0, 0, 45713249, 0, 0, 0, 0, 0,
  0, 62290081, 0, 0, 62490465, 0, 0, 0, 0, 0, 0, 79067297,
  0, 0, 79267681, 0, 0, 0, 0, 0, 0, 95844513, 0, 0,
  96044897, 96110433, 93877937, 45512865, 62290081, 79067297, 95844513, 0, 93879137, 0, 0, 0,
  0, 0, 0, 0, 0, 93879137, 0, 93894497, 94075041, 0, 0, 0,
  0, 0, 0, 0, 93894497, 0, 94078817, 0, 0, 45713249, 62490465, 79267681,
  96044897, 0, 94075041, 94078817, 0, 0, 0, 0, 0, 0, 96110433
]⟩
  edges := 20
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed44 : ShortBoxWitness where
  report := ⟨8972321949695, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 641076987745, 696914642785, 0, 0,
  0, 0, 0, 0, 507145197730, 0, 641075673250, 0, 0, 0, 0, 0,
  0, 0, 507147553315, 0, 641068463635, 696952321555, 0, 0, 0, 0, 0, 0,
  507130776100, 0, 640800028180, 696683886100, 0, 0, 0, 0, 0, 0, 507145005205, 0,
  0, 696910248085, 0, 0, 0, 0, 0, 0, 0, 0, 641075423350, 696910190710,
  0, 0, 0, 0, 0, 0, 0, 0, 655558455655, 724058710375, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 723535540825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  32368767510, 0, 40972403478, 45253669398, 0, 0, 0, 0, 0, 0, 0, 0,
  40972333415, 45253599591, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45220967001, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023043606, 0, 2560770838, 2828349974, 0, 0, 0, 0,
  0, 0, 0, 0, 2504204647, 2828345703, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826310233
]⟩, 2, [5, 6, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 0, 45778785, 0, 0, 0, 0,
  0, 62290082, 0, 0, 0, 0, 0, 0, 0, 0, 0, 79067298,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 95844514, 0, 0,
  96044897, 0, 93877937, 93877938, 62290082, 79067298, 95844514, 0, 93879137, 0, 0, 0,
  0, 0, 0, 0, 0, 93879137, 0, 93894497, 0, 0, 0, 0,
  0, 0, 0, 0, 93894497, 0, 94078817, 44795745, 0, 0, 0, 0,
  96044897, 0, 0, 94078817, 0, 0, 0, 45778785, 0, 0, 0, 0,
  0, 44795745
]⟩
  edges := 20
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed45 : ShortBoxWitness where
  report := ⟨9109760903167, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 641061259105, 701192832865, 0, 0,
  0, 0, 0, 0, 507147553330, 0, 641085240850, 701247288850, 0, 0, 0, 0,
  0, 0, 507144149155, 0, 641058896035, 0, 0, 0, 0, 0, 0, 0,
  507168465700, 0, 640548369940, 700710417940, 0, 0, 0, 0, 0, 0, 507144022165, 0,
  0, 701188438165, 0, 0, 0, 0, 0, 0, 0, 0, 641058711670, 701188380790,
  0, 0, 0, 0, 0, 0, 0, 0, 655575228775, 724058710375, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 723535540825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  32368767510, 0, 40973451798, 45253669398, 0, 0, 0, 0, 0, 0, 0, 0,
  40973377895, 45253599591, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45220967001, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023043606, 0, 2560836118, 2828349974, 0, 0, 0, 0,
  0, 0, 0, 0, 2504204647, 2740199783, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826310233
]⟩, 2, [5, 6, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93877939, 0, 0, 0, 62556001, 0, 0, 0, 0, 0, 79067299,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 95844515, 0, 0,
  96044897, 0, 93877937, 93877938, 93877939, 79067299, 95844515, 0, 93879137, 0, 0, 0,
  0, 0, 0, 0, 0, 93879137, 0, 93894497, 0, 0, 0, 0,
  0, 0, 0, 0, 93894497, 0, 94078817, 61572961, 0, 0, 0, 0,
  96044897, 0, 0, 94078817, 0, 0, 0, 0, 62556001, 0, 0, 0,
  0, 61572961
]⟩
  edges := 20
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed46 : ShortBoxWitness where
  report := ⟨9384638810111, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 640793872225, 705219364705, 0, 0,
  0, 0, 0, 0, 507168465970, 0, 640833582610, 705273820690, 0, 0, 0, 0,
  0, 0, 507168465955, 0, 640565147155, 705005385235, 0, 0, 0, 0, 0, 0,
  507127371940, 0, 640790460580, 0, 0, 0, 0, 0, 0, 0, 507127310485, 0,
  0, 705214970005, 0, 0, 0, 0, 0, 0, 0, 0, 640790341750, 705214912630,
  0, 0, 0, 0, 0, 0, 0, 0, 655591940455, 724058710375, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 723535540825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  32368767510, 0, 40974496278, 45253669398, 0, 0, 0, 0, 0, 0, 0, 0,
  40974360935, 45253599591, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45220967001, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2024026646, 0, 2560897558, 2828349974, 0, 0, 0, 0,
  0, 0, 0, 0, 2504204647, 2756911463, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826310233
]⟩, 2, [5, 6, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93877939, 0, 0, 0, 0, 0, 0, 0, 0, 0, 93877940,
  0, 0, 0, 79333217, 0, 0, 0, 0, 0, 95844516, 0, 0,
  96044897, 0, 93877937, 93877938, 93877939, 93877940, 95844516, 0, 93879137, 0, 0, 0,
  0, 0, 0, 0, 0, 93879137, 0, 93894497, 0, 0, 0, 0,
  0, 0, 0, 0, 93894497, 0, 94078817, 78350177, 0, 0, 0, 0,
  96044897, 0, 0, 94078817, 0, 0, 0, 0, 0, 79333217, 0, 0,
  0, 78350177
]⟩
  edges := 20
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed47 : ShortBoxWitness where
  report := ⟨9934394623999, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 642776437810, 711227479090, 0, 0, 0, 0,
  0, 0, 0, 0, 642776437795, 711227479075, 0, 0, 0, 0, 0, 0,
  0, 0, 642776437540, 711227478820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 655607669095, 724058710375, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 723535540825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 9719875425, 13998065505, 18024597345, 0, 27792851745, 0, 0,
  0, 0, 0, 0, 14052521490, 18079053330, 24032711730, 27792851730, 0, 0, 40173527346, 44451717426,
  0, 0, 0, 17810617875, 24032711715, 27792851475, 0, 0, 40173527331, 44451717411, 0, 0,
  0, 0, 24032711460, 27792847380, 0, 0, 40173527332, 44451717412, 0, 0, 0, 0,
  0, 0, 0, 0, 40926004005, 45220971301, 0, 0, 0, 0, 0, 0,
  32368767510, 0, 40975479318, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36863943015,
  40975409511, 45253599591, 0, 0, 0, 0, 0, 0, 0, 0, 40067274360, 44362241656,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45220967001, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2303926631, 2504204647, 2772640103, 0, 0, 0, 0, 0, 0,
  0, 0, 2503087736, 2771523192, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826310233
]⟩, 3, [6, 7, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93877939, 0, 0, 0, 0, 0, 0, 0, 0, 0, 93877940,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  96044897, 96110433, 93877937, 93877938, 93877939, 93877940, 0, 0, 93879137, 0, 94935905, 93891425,
  0, 0, 0, 0, 0, 93879137, 0, 93894497, 0, 0, 0, 0,
  0, 0, 0, 0, 93894497, 0, 94078817, 95127393, 0, 0, 0, 0,
  96044897, 94935905, 0, 94078817, 0, 0, 0, 0, 0, 0, 96110433, 93891425,
  0, 95127393, 0, 0, 0, 0, 0, 0, 0, 0, 93879473, 0,
  94936241, 93891761, 0, 0, 0, 0, 0, 0, 93879474, 45909857, 0, 0,
  0, 0, 0, 0, 0, 0, 93879475, 62687073, 0, 0, 0, 0,
  0, 0, 0, 0, 93879476, 79464289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 96241505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93899617, 0, 0, 93879233, 93879234, 93879235, 93879236, 0, 0, 0, 0,
  0, 0, 0, 46892897, 63670113, 80447329, 97224545, 93895777, 0, 0, 0, 0,
  94936001, 0, 0, 0, 0, 0, 0, 0, 0, 0, 93891521
]⟩
  edges := 22
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed48 : ShortBoxWitness where
  report := ⟨11033906251775, ⟨#[
  0, 0, 0, 0, 0, 0, 509634495265, 0, 0, 714987619105, 0, 0,
  0, 0, 0, 0, 509634495250, 0, 0, 714987619090, 0, 0, 0, 0,
  0, 0, 509634494995, 0, 0, 714987618835, 0, 0, 0, 0, 0, 0,
  509634490900, 0, 0, 714987614740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 641076390535, 724058710375, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 723535540825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 9719875425, 13998065505, 18024597345, 0, 27792851745, 31852155681, 0,
  0, 44686725921, 0, 0, 14052521490, 18079053330, 24032711730, 27792851730, 31852155666, 0, 40926008370, 44686725906,
  0, 0, 0, 17810617875, 24032711715, 27792851475, 31852155411, 0, 40926008355, 44686725651, 0, 0,
  0, 0, 24032711460, 27792847380, 31852155412, 0, 40926008100, 44686725652, 0, 0, 0, 0,
  0, 0, 32386401061, 0, 40926004005, 45220971301, 0, 0, 0, 0, 0, 0,
  32368767510, 0, 0, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36863943015,
  40049404551, 45253599591, 0, 0, 0, 0, 0, 0, 0, 0, 40067274360, 44581463448,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45220967001, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2303926631, 2504204647, 2828345703, 0, 0, 0, 0, 0, 0,
  0, 0, 2503087736, 2786272664, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826310233
]⟩, 3, [6, 7, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 45713249, 0, 0, 0, 0, 0,
  0, 93877939, 0, 0, 62490465, 0, 0, 0, 0, 0, 0, 93877940,
  0, 0, 79267681, 0, 0, 0, 0, 0, 0, 0, 95914593, 0,
  96044897, 96110433, 93877937, 93877938, 93877939, 93877940, 0, 0, 93879137, 0, 0, 93891425,
  0, 0, 0, 0, 95914593, 93879137, 0, 93894497, 0, 0, 0, 0,
  0, 0, 0, 0, 93894497, 0, 94078817, 93895265, 0, 45713249, 62490465, 79267681,
  96044897, 0, 0, 94078817, 0, 0, 0, 0, 0, 0, 96110433, 93891425,
  0, 93895265, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 45909857, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 62687073, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 79464289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 96241505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93899617, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 46892897, 63670113, 80447329, 97224545, 93895777
]⟩
  edges := 36
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed49 : ShortBoxWitness where
  report := ⟨17768415038463, ⟨#[
  0, 0, 0, 0, 0, 444690748465, 0, 581475849265, 0, 728120841265, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 444690748435, 0, 581475849235, 0, 728120841235, 0, 0, 0, 0, 0, 444690748180,
  0, 581475848980, 0, 728120840980, 0, 0, 0, 0, 0, 444690744085, 0, 0,
  0, 728120836885, 0, 0, 0, 0, 0, 0, 0, 0, 0, 696910190710,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727261980280, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 27792847380, 32373887764, 36283437844, 0, 45507552020, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  32368767270, 36863939190, 0, 45453873782, 0, 0, 0, 0, 0, 0, 0, 36863939175,
  0, 45453873767, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45453873784,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737052692, 2023043604, 2271367956, 0, 2844221972,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023043366, 2303996198, 0, 2840867110, 0, 0, 0, 0,
  0, 0, 0, 2303996199, 0, 2840867111, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2840793720
]⟩, 2, [3, 5, 6, 7, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 44664753, 0, 40339889, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 62359970, 0, 62490466, 0, 0, 0, 0, 0, 0, 0,
  79137186, 0, 79267682, 0, 0, 0, 0, 0, 0, 0, 95914402, 0,
  96044898, 0, 0, 93877938, 0, 0, 0, 0, 93879138, 93894258, 0, 0,
  44664753, 0, 62359970, 79137186, 95914402, 93879138, 0, 93894498, 0, 94025570, 0, 0,
  0, 0, 0, 93894258, 93894498, 0, 94078818, 0, 40339889, 0, 62490466, 79267682,
  96044898, 0, 0, 94078818, 0, 0, 0, 0, 0, 0, 0, 0,
  94025570
]⟩
  edges := 20
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed50 : ShortBoxWitness where
  report := ⟨19829999273983, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 581608751905, 0, 714987619105, 0, 0,
  0, 0, 0, 0, 517986145330, 581608751890, 0, 714987619090, 0, 0, 0, 0,
  0, 0, 517986145315, 581608751635, 0, 714987618835, 0, 0, 0, 0, 0, 0,
  517986145060, 581608747540, 0, 714987614740, 0, 0, 0, 0, 0, 0, 517986140965, 0,
  0, 728120771365, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 713303415175, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727262041720, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 9719875425, 13998065505, 18024597345, 0, 27792851745, 31852938017, 36350546721,
  0, 44686725921, 0, 0, 14052521490, 18079053330, 24032711730, 27792851730, 31852938002, 36350546706, 40926008370, 44686725906,
  0, 0, 0, 17810617875, 24032711715, 27792851475, 31852937747, 36350546451, 40926008355, 44686725651, 0, 0,
  0, 0, 24032711460, 27792847380, 31852933652, 36350546452, 40926008100, 44686725652, 0, 0, 0, 0,
  0, 0, 32374133541, 36949803813, 40926004005, 45507547941, 0, 0, 0, 0, 0, 0,
  32368767510, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36863943015,
  0, 45453877607, 0, 0, 0, 0, 0, 0, 0, 0, 40067274360, 45452760696,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2303926631, 0, 2840797543, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2840729208
]⟩, 3, [6, 7, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 93877937, 94005169, 0, 0, 0, 0, 0,
  0, 0, 0, 93877938, 0, 0, 45713249, 0, 0, 0, 0, 0,
  0, 93877939, 0, 0, 62490465, 0, 0, 0, 0, 0, 0, 93877940,
  0, 0, 79267681, 0, 0, 0, 0, 0, 0, 0, 0, 95984225,
  96044897, 0, 93877937, 93877938, 93877939, 93877940, 0, 0, 93879137, 0, 0, 0,
  94005169, 0, 0, 0, 0, 93879137, 0, 93894497, 0, 0, 0, 0,
  0, 0, 95984225, 0, 93894497, 0, 94078817, 0, 0, 45713249, 62490465, 79267681,
  96044897, 0, 0, 94078817, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 93899617, 0, 94030689, 0, 0, 0, 0, 0, 0, 0, 0,
  94156641, 0, 0, 0, 0, 0, 0, 93895777, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 94095201, 0, 0, 94095969, 0, 0,
  0, 0, 0, 94026849, 0, 0, 94157409
]⟩
  edges := 31
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_seed51 : ShortBoxWitness where
  report := ⟨1204873594879, ⟨#[
  0, 0, 0, 0, 0, 444684510625, 0, 0, 0, 709513283425, 0, 0,
  230341183810, 315803936050, 386924057650, 444684524050, 0, 0, 654816465970, 709552010770, 0, 0, 0, 315803936035,
  386924057635, 444684458515, 0, 0, 654816465955, 709283575315, 0, 0, 0, 0, 0, 0,
  0, 0, 654816465700, 709509937300, 0, 0, 0, 0, 0, 444684509605, 0, 0,
  0, 693226783525, 0, 0, 0, 0, 0, 0, 517882403350, 0, 0, 709509814390,
  0, 0, 0, 0, 0, 0, 0, 589537059175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 636499924600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 709795866505, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 14304179730, 0, 22357243410, 0, 0, 0, 40926008370, 44368950802,
  0, 0, 0, 0, 22088807955, 0, 0, 0, 40926008355, 44368950803, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40926004005, 43326673957, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 44344371081, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 882406930, 0, 1419277842, 0,
  0, 0, 2557875250, 2707917122, 0, 0, 0, 0, 1419277843, 0, 0, 0,
  2557875235, 2707917123, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2557874981, 2707917125, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2770429833
]⟩, 2, [1, 2, 4, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  96044897, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 77101985, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 95127393, 0, 0, 0, 0,
  96044897, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  77101985, 95127393
]⟩
  edges := 21
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

def fiveEarLiftSeeds1 : Array ShortBoxWitness :=
  #[group5_seed0, group5_seed1, group5_seed2, group5_seed3, group5_seed4, group5_seed5, group5_seed6, group5_seed7, group5_seed8, group5_seed9, group5_seed10, group5_seed11, group5_seed12, group5_seed13, group5_seed14, group5_seed15, group5_seed16, group5_seed17, group5_seed18, group5_seed19, group5_seed20, group5_seed21, group5_seed22, group5_seed23, group5_seed24, group5_seed25, group5_seed26, group5_seed27, group5_seed28, group5_seed29, group5_seed30, group5_seed31, group5_seed32, group5_seed33, group5_seed34, group5_seed35, group5_seed36, group5_seed37, group5_seed38, group5_seed39, group5_seed40, group5_seed41, group5_seed42, group5_seed43, group5_seed44, group5_seed45, group5_seed46, group5_seed47, group5_seed48, group5_seed49, group5_seed50, group5_seed51]

end RamseyC11.CliqueProfiles
end

section
namespace RamseyC11.CliqueProfiles

open RamseyC9 SixEarExtension K6EarCores

set_option maxRecDepth 8192

def nineMarked (mask : Nat) : Profile 9 :=
  (List.finRange 9).filter (fun i => mask.testBit i.val)

def nineLift (core marks : Nat) : Nat := 2^36*marks+core

theorem liftNine_preserves {G : Graph n}
    {f : Fin 9→Fin n} {x : Fin n} {core : Nat} (bound : core < 2^36)
    (oldEdges : ∀ i j, packedGraph core i j=true ↔ G.Adj (f i) (f j))
    (marks : Nat) (bits : ∀ i : Fin 9, marks.testBit i.val=true ↔ G.Adj x (f i)) :
    ∀ (i j : Fin 10), packedGraph (nineLift core marks) i j=true ↔
      G.Adj (Fin.lastCases x f i) (Fin.lastCases x f j) := by
  have old (i j : Fin 9) (ne : i ≠ j) : pairBit i.castSucc j.castSucc < 36 := by
    exact (show ∀ a b : Fin 9, a ≠ b → pairBit a.castSucc b.castSucc < 36 by decide) i j ne
  have entry (i : Fin 9) : pairBit i.castSucc (Fin.last 9) = 36+i.val := by
    exact (show ∀ i : Fin 9, pairBit i.castSucc (Fin.last 9) = 36+i.val by decide) i
  have distinct (i : Fin 9) : Fin.last 9 ≠ i.castSucc :=
    fun e => by have t := congrArg Fin.val e; change 9=i.val at t; have := i.isLt; omega
  have last (i : Fin 9) : packedGraph (nineLift core marks) (Fin.last 9) i.castSucc=true ↔ G.Adj x (f i) := by
    rw [packedGraph_flip,packedGraph,decide_eq_true (Ne.symm (distinct i)),Bool.true_and,entry,nineLift,
      Nat.testBit_two_pow_mul_add _ bound]
    simpa only [show ¬36+i.val<36 by omega,ite_false,show 36+i.val-36=i.val by omega] using bits i
  intro i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [Fin.lastCases_castSucc,Fin.lastCases_last]
  · simp [packedGraph,G.loopless]
  · exact last _
  · rw [← packedGraph_flip]
    exact (last _).trans ⟨G.symmetric,G.symmetric⟩
  · rename_i i j
    by_cases eq : i=j
    · subst j
      simp [packedGraph,G.loopless]
    · have neCast : i.castSucc ≠ j.castSucc := fun e => eq (Fin.castSucc_inj.mp e)
      have oldBit : pairBit i.castSucc j.castSucc = pairBit i j := rfl
      have both := oldEdges i j
      simp only [packedGraph,decide_eq_true eq,Bool.true_and] at both
      simpa only [packedGraph,decide_eq_true neCast,Bool.true_and,nineLift,
        Nat.testBit_two_pow_mul_add _ bound,oldBit,show pairBit i j < 36 from old i j eq,ite_true] using both

structure FiveEarLift where
  core : Nat
  labels : List (Fin 9)
  missing : Bool
  tags : Array Nat

private def FiveEarLift.test (seeds : Array ShortBoxWitness) (ears : Array Nat)
    (A : FiveEarLift) (marks : Nat) : Bool :=
  if !(A.labels.any (fun i => marks.testBit i.val)) then true
  else if !A.missing && decide ((nineMarked marks).length ≤ 1) then true
  else
    match (A.tags[marks/16]?).map (fun x => (x >>> (12*(marks%16))) % 4096) with
    | none => false
    | some tag =>
      let host := nineLift A.core marks
      if tag<1024 then recordedSixClique host tag
      else if tag<2048 then
        match ears[tag-1024]? with
        | none => false
        | some word => checkedEarWordFor (k:=5) (by decide : 5≤10) 4 4 (packedGraph host) word
      else
        match seeds[tag-2048]? with
        | none => false
        | some seed => seed.covers host host

def FiveEarLift.checked (seeds : Array ShortBoxWitness) (ears : Array Nat)
    (A : FiveEarLift) : Bool :=
  decide (A.core<2^36) &&
    (if A.missing then A.labels.length == 1 && A.labels.all (fun i => decide (packedDegree A.core i ≤ 8))
      else decide A.labels.Nodup && decide (32 < (A.labels.map (fun i => 9-packedDegree A.core i)).sum)) &&
    (List.range 512).all (A.test seeds ears)

private theorem reflexivePackedSubset (x : Nat) : packedSubset x x := by
  apply subset_bits.mpr
  exact fun _ e => e

theorem prefixNine {G : Graph n} {f : Fin 10→Fin n} {code : Nat}
    (correct : ∀ i j, packedGraph code i j=true ↔ G.Adj (f i) (f j)) :
    ∀ i j : Fin 9, packedGraph (code%2^36) i j=true ↔ G.Adj (f i.castSucc) (f j.castSucc) := by
  intro i j
  by_cases e : i=j
  · subst j
    simp [packedGraph,G.loopless]
  have ne : i.castSucc≠j.castSucc := fun eq => e (Fin.castSucc_inj.mp eq)
  have small : pairBit i j<36 :=
    (show ∀ a b : Fin 9, a≠b → pairBit a b<36 by decide +kernel) i j e
  have eq : pairBit i.castSucc j.castSucc=pairBit i j := rfl
  have near := correct i.castSucc j.castSucc
  simp only [packedGraph,eq,decide_eq_true ne,Bool.true_and] at near
  simpa only [packedGraph,decide_eq_true e,Bool.true_and,Nat.testBit_mod_two_pow,
    decide_eq_true small] using near

private theorem FiveEarLift.profiles (A : FiveEarLift) (seeds : Array ShortBoxWitness)
    (ears : Array Nat) {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 9→Fin n} (F : AttachmentFrame f)
    (correct : ∀ i j, packedGraph A.core i j=true ↔ G.Adj (f i) (f j))
    (absent : NoEarAtLengths G (fun i : Fin 5 => f (i.castAdd 4)) 4 4)
    (ok : A.checked seeds ears=true) (x : Fin n) (hx : x∈F.out)
    {i : Fin 9} (hi : i∈A.labels) (xi : G.Adj x (f i)) :
    A.missing=false ∧ (externalProfile (G:=G) f x).length≤1 := by
  classical
  have cube := Bool.and_eq_true_iff.mp ok
  have small : A.core<2^36 := of_decide_eq_true (Bool.and_eq_true_iff.mp cube.1).1
  let marks := bitWord 9 (fun j => decide (G.Adj x (f j)))
  have bound : marks<512 := bitWord_lt _
  have bits (j : Fin 9) : marks.testBit j.val=true ↔ G.Adj x (f j) := by
    unfold marks
    rw [bitWord_bit]
    exact ⟨of_decide_eq_true,decide_eq_true⟩
  have hit : (A.labels.any (fun i => marks.testBit i.val))=true :=
    List.any_eq_true.mpr ⟨i,hi,(bits i).mpr xi⟩
  have done := List.all_eq_true.mp cube.2 marks (List.mem_range.mpr bound)
  unfold FiveEarLift.test at done
  simp only [hit,Bool.not_true,Bool.false_eq_true,ite_false] at done
  split at done
  · rename_i single
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp single
    refine ⟨by cases q : A.missing <;> simp_all,?_⟩
    have eq : externalProfile (G:=G) f x = nineMarked marks := by
      unfold externalProfile nineMarked
      exact List.filter_congr (fun j _ => by
        apply Bool.eq_iff_iff.mpr
        exact ⟨fun e => (bits j).mpr (of_decide_eq_true e),
          fun e => decide_eq_true ((bits j).mp e)⟩)
    rw [eq]
    exact of_decide_eq_true b
  · have eq (j : Fin 5) :
        (j.castAdd 5 : Fin 10) = (j.castAdd 4 : Fin 9).castSucc := Fin.ext rfl
    let g : Fin 10→Fin n := Fin.lastCases x f
    have inj := injective_lastCases x F.injective (fun j e => F.fresh _ hx j e.symm)
    obtain ⟨U⟩ := exists_attachmentFrame g inj
    have preserved := liftNine_preserves small correct marks bits
    have lack : NoEarAtLengths G (fun i : Fin 5 => g (i.castAdd 5)) 4 4 := by
      simpa only [g,eq,Fin.lastCases_castSucc] using absent
    split at done
    · contradiction
    · rename_i tag read
      split at done
      · exact False.elim (h.no_six_clique (recordedSixClique_sound U done
          (fun i j e => (preserved i j).mp e)))
      · split at done
        · split at done
          · contradiction
          · exact (checkedEarWordFor_sound (by decide : 5≤10) 4 4 g inj _
              (fun i j e => (preserved i j).mp e) lack done).elim
        · split at done
          · contradiction
          · rename_i seed _
            exact (seed.rejects h U (reflexivePackedSubset _) (reflexivePackedSubset _)
              preserved lack done).elim

theorem FiveEarLift.impossible (A : FiveEarLift) (seeds : Array ShortBoxWitness)
    (ears : Array Nat) {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 9→Fin n} (F : AttachmentFrame f)
    (correct : ∀ i j, packedGraph A.core i j=true ↔ G.Adj (f i) (f j))
    (absent : NoEarAtLengths G (fun i : Fin 5 => f (i.castAdd 4)) 4 4)
    (ok : A.checked seeds ears=true) : False := by
  classical
  have ⟨_,degrees⟩ := packed_edge_degree_eq correct
  have summary := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  by_cases miss : A.missing=true
  · simp only [miss,ite_true] at summary
    obtain ⟨one,degree⟩ := Bool.and_eq_true_iff.mp summary
    have positive : 0 < A.labels.length := by rw [eq_of_beq one]; decide
    obtain ⟨i,hi⟩ := List.length_pos_iff_exists_mem.mp positive
    obtain ⟨x,hx,xi⟩ := exists_label_neighbour F (minimum_degree_nine h)
      (show G.degreeIn (labelList f) (f i)≤8 from
        degrees i ▸ of_decide_eq_true (List.all_eq_true.mp degree i hi))
    have only := A.profiles seeds ears h F correct absent ok x hx hi xi
    exact Bool.noConfusion (miss.symm.trans only.1)
  · have notMiss : A.missing=false := Bool.eq_false_iff.mpr miss
    simp only [notMiss,Bool.false_eq_true,ite_false] at summary
    obtain ⟨nd,total⟩ := Bool.and_eq_true_iff.mp summary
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
      have maxOne := (A.profiles seeds ears h F correct absent ok x out hi (of_decide_eq_true first)).2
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
    have lower := sum_le_pointwise A.labels (fun i => 9-packedDegree A.core i)
      (fun i => (N i).length) lower
    have demand : 32 < (A.labels.map (fun i => 9-packedDegree A.core i)).sum :=
      of_decide_eq_true total
    have size := F.size
    have nmax := h.orderUpper
    omega

structure CertifiedFiveEarLift (seeds : Array ShortBoxWitness) (ears : Array Nat) where
  lift : FiveEarLift
  checked : lift.checked seeds ears=true

theorem no_five_ear_retained_lift {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10→Fin n} (F : AttachmentFrame f) {code : Nat}
    (correct : ∀ i j, packedGraph code i j=true ↔ G.Adj (f i) (f j))
    (absent : NoEarAtLengths G (fun i : Fin 5 => f (i.castAdd 5)) 4 4)
    {seeds : Array ShortBoxWitness} {ears : Array Nat}
    (report : CertifiedFiveEarLift seeds ears)
    (coreEq : report.lift.core=code%2^36) : False := by
  let g (i : Fin 9) := f i.castSucc
  have inj : Function.Injective g := fun i j e => Fin.castSucc_inj.mp (F.injective e)
  obtain ⟨B⟩ := exists_attachmentFrame g inj
  have no : NoEarAtLengths G (fun i : Fin 5 => g (i.castAdd 4)) 4 4 := by
    have place (i : Fin 5) : (i.castAdd 4 : Fin 9).castSucc=i.castAdd 5 := Fin.ext rfl
    simpa only [g,place] using absent
  apply report.lift.impossible seeds ears h B _ no report.checked
  rw [coreEq]
  exact prefixNine correct

end RamseyC11.CliqueProfiles
end
