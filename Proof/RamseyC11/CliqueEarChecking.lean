module
import all RamseyC11.CliqueEarEncoding
import all RamseyC11.FiveClique.Part02

namespace RamseyC11.CliqueProfiles

open RamseyC9 SixEarExtension K6EarCores

def EarTable.checkedFor {m q : Nat} (wide : q≤m) (lower upper : Nat) (T : EarTable m) (core : Nat) : Bool :=
  [0,1,2].all (fun d => (List.finRange m).all fun i => (List.finRange m).all fun j =>
    (T.word d i j == 0) ||
    checkedEarWordFor (k:=q) (by omega : q≤m+(d+1)) lower upper
      (extendedEdgesFor (packedGraph core) d [i] [j]) (T.word d i j))

theorem EarTable.no_link_for {G : Graph n} {m q : Nat} (wide : q≤m) {lower upper : Nat} {f : Fin m → Fin n}
    (F : AttachmentFrame f) {T : EarTable m} {core : Nat}
    (keep : ∀ i j, packedGraph core i j = true → G.Adj (f i) (f j))
    (check : T.checkedFor wide lower upper core=true)
    (absent : NoEarAtLengths G (fun i : Fin q => f (i.castLE wide)) lower upper)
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
  have limit : q≤m+(d+1) := by omega
  apply checkedEarWordFor_sound limit lower upper (extendLabelFor f P)
    (extendLabel_injectiveFor F P stay) _ adj _ yes
  have left (k : Fin q) :
      k.castLE limit = (k.castLE wide).castAdd (d+1) := Fin.ext rfl
  simpa only [left,extendLabelFor,Fin.addCases_left] using absent

theorem combinedRules_sound_for {G : Graph n} {m q : Nat} (wide : q≤m) {lower upper : Nat} {f : Fin m→Fin n}
    (F : AttachmentFrame f) {cycles : PathTable m} {ears : EarTable m} {core : Nat}
    (keep : ∀ i j, packedGraph core i j = true → G.Adj (f i) (f j))
    (cyclesOK : cycles.checked core=true) (earsOK : ears.checkedFor wide lower upper core=true)
    (avoid : ¬ ContainsC11 G) (absent : NoEarAtLengths G (fun i : Fin q => f (i.castLE wide)) lower upper) :
    ProfileSound (G:=G) F (combinedRules cycles ears) := by
  classical
  have forbidden {x y : Fin n} {d : Nat} {i j : Fin m} (small : d≤2)
      (outside : G.HasPathIn d x y F.out) (xi : G.Adj x (f i)) (yj : G.Adj y (f j))
      (yes : combinedBlocked cycles ears d i j=true) : False :=
    (Bool.or_eq_true_iff.mp yes).elim
      (cycles.no_link F keep cyclesOK avoid small outside xi yj)
      (ears.no_link_for wide F keep earsOK absent small outside xi yj)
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



/-- A seed records paths in a lower graph. Its degree and edge budgets
are checked against an upper graph for each interval where it is used. -/
structure CliqueBoxSeed (m q lower upper : Nat) (wide : q≤m) where
  report : Rejection m
  ears : EarTable m
  edges : Nat
  validPaths : report.paths.checked report.core=true
  validEars : ears.checkedFor wide lower upper report.core=true
  validBudget : report.budgetFor (combinedRules report.paths ears) edges=true

private def cheapDegreeUnderNine {m : Nat} (code : Nat) (i : Fin m) : Bool :=
  if m≤9 then true
  else if e : m=10 then degreeUnderNine code (i.cast e)
  else decide (packedDegree code i≤8)

private theorem cheapDegreeUnderNine_sound {m code : Nat} {i : Fin m}
    (yes : cheapDegreeUnderNine code i=true) : packedDegree code i≤8 := by
  unfold cheapDegreeUnderNine at yes
  split at yes
  · rename_i tiny
    let f (j : Fin m) := packedGraph code i j
    have eq : (List.finRange m).countP f = ((List.finRange m).erase i).countP f := by
      rw [(List.perm_cons_erase (List.mem_finRange i)).countP_eq f]
      simp [f,packedGraph]
    have room := List.countP_le_length (p:=f) (l:=(List.finRange m).erase i)
    rw [List.length_erase_of_mem (List.mem_finRange i),List.length_finRange] at room
    change (List.finRange m).countP f ≤ 8
    rw [eq]
    have positive := i.isLt
    omega
  · split at yes
    · rename_i e
      subst m
      exact degreeUnderNine_sound yes
    · exact of_decide_eq_true yes

private def cheapEdgeCount (m code : Nat) : Nat :=
  if m=10 then fastEdgesTen code else packedEdges m code

private theorem cheapEdgeCount_eq (m code : Nat) : cheapEdgeCount m code=packedEdges m code := by
  unfold cheapEdgeCount
  split
  · subst m
    exact fastEdgesTen_exact _
  · rfl

def CliqueBoxSeed.covers {m q lower upper : Nat} {wide : q≤m}
    (s : CliqueBoxSeed m q lower upper wide) (lo hi : Nat) : Bool :=
  (s.report.core &&& lo == s.report.core) &&
    s.report.selected.all (cheapDegreeUnderNine hi) &&
    (s.report.kind==2 || decide (cheapEdgeCount m hi≤s.edges))

theorem CliqueBoxSeed.rejects {G : Graph n} (h : MinimalDensityCounterexample G)
    {m q lower upper : Nat} {wide : q≤m} (positive : 0<m)
    {f : Fin m→Fin n} (F : AttachmentFrame f)
    (s : CliqueBoxSeed m q lower upper wide) {code lo hi : Nat}
    (lowerCode : packedSubset lo code) (upperCode : packedSubset code hi)
    (correct : ∀ i j, packedGraph code i j=true ↔ G.Adj (f i) (f j))
    (absent : NoEarAtLengths G (fun i : Fin q => f (i.castLE wide)) lower upper)
    (yes : s.covers lo hi=true) : False := by
  obtain ⟨⟨incl,deg⟩,bound⟩ := Bool.and_eq_true_iff.mp yes |>.imp Bool.and_eq_true_iff.mp id
  have keep : ∀ i j, packedGraph s.report.core i j=true → G.Adj (f i) (f j) :=
    fun i j strong => (correct i j).mp (packedGraph_mono lowerCode (packedGraph_mono (eq_of_beq incl) strong))
  obtain ⟨edges,degs⟩ := packed_edge_degree_eq correct
  have degree (i : Fin m) (hi : i∈s.report.selected) : G.degreeIn (labelList f) (f i)≤8 :=
    degs i ▸ Nat.le_trans (packedDegree_mono upperCode i) (cheapDegreeUnderNine_sound (List.all_eq_true.mp deg i hi))
  have good := combinedRules_sound_for wide F keep s.validPaths s.validEars h.restrictions.noCycle absent
  rcases Bool.or_eq_true_iff.mp bound with onlyDegree | e
  · have alternate : s.report.budgetFor (combinedRules s.report.paths s.ears) (packedEdges m code)=true := by
      have kind := eq_of_beq onlyDegree
      have verified := s.validBudget
      unfold Rejection.budgetFor at verified ⊢
      simpa only [kind,Nat.reduceEqDiff,ite_false,ite_true] using verified
    exact s.report.excludedUsing h F positive good (by rw [edges]; exact Nat.le_refl _) degree alternate
  · exact s.report.excludedUsing h F positive good
      (edges ▸ Nat.le_trans (packedEdges_mono upperCode m) (cheapEdgeCount_eq m hi ▸ of_decide_eq_true e))
      degree s.validBudget

/-- The plan contains independently checked local witnesses. The
decoding of the interval partition uses only its numeric leaf tags. -/
structure CliqueBoxPlan (q e lower upper : Nat) where
  first : Fin e
  last : Fin e
  spine : Nat
  seeds : Array (CliqueBoxSeed (q+e) q lower upper (Nat.le_add_right _ _))
  ears : Array Nat
  accepted : Nat→Bool
  exactCore : Bool

private def cliqueLeaf {q e lower upper : Nat} (P : CliqueBoxPlan q e lower upper)
    (lo hi tag : Nat) : Bool :=
  if tag=45 then (List.finRange q).any fun i => (List.finRange q).any fun j =>
    decide (i.val<j.val ∧ earRow q e P.spine hi j < earRow q e P.spine lo i)
  else if tag=46 then !earEndsPresent (q:=q) hi P.first P.last
  else if tag=47 then P.accepted hi && (!P.exactCore || lo==hi)
  else if tag<1072 then recordedClique (q+e) (q+1) lo (tag-48)
  else if tag<4096 then match P.ears[tag-1072]? with
    | none => false
    | some word => checkedEarWordFor (k:=q) (Nat.le_add_right q e) lower upper (packedGraph lo) word
  else match P.seeds[tag-4096]? with
    | none => false
    | some s => s.covers lo hi

private theorem cliqueLeaf_sound {q e lower upper : Nat} (P : CliqueBoxPlan q e lower upper)
    {G : Graph n} (h : MinimalDensityCounterexample G) (positive : 0<q+e)
    {f : Fin (q+e)→Fin n} (F : AttachmentFrame f) {x lo hi tag : Nat}
    (loX : packedSubset lo x) (xHi : packedSubset x hi)
    (correct : ∀ i j, packedGraph x i j=true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered q e P.spine x) (present : earEndsPresent (q:=q) x P.first P.last=true)
    (noClique : ¬G.ContainsClique (q+1))
    (absent : NoEarAtLengths G (fun i : Fin q => f (i.castAdd e)) lower upper)
    (yes : cliqueLeaf P lo hi tag=true) : ∃ t, packedSubset x t ∧ P.accepted t=true ∧ (P.exactCore=true → x=t) := by
  have keep : ∀ i j, packedGraph lo i j=true → G.Adj (f i) (f j) :=
    fun i j a => (correct i j).mp (packedGraph_mono loX a)
  unfold cliqueLeaf at yes
  split at yes
  · obtain ⟨i,_,other⟩ := List.any_eq_true.mp yes
    obtain ⟨j,_,bad⟩ := List.any_eq_true.mp other
    obtain ⟨order,impossible⟩ : i.val<j.val ∧ earRow q e P.spine hi j < earRow q e P.spine lo i :=
      of_decide_eq_true bad
    have lower := earRow_mono (spine:=P.spine) (e:=e) loX i
    have upper := earRow_mono (spine:=P.spine) (e:=e) xHi j
    have sorted := sorted i j order
    omega
  split at yes
  · exact False.elim (Bool.noConfusion (yes.symm.trans
      (congrArg Bool.not (earEndsPresent_mono xHi present))))
  split at yes
  · obtain ⟨accept,tie⟩ := Bool.and_eq_true_iff.mp yes
    refine ⟨hi,xHi,accept,fun exactCore => ?_⟩
    have eq : lo=hi := eq_of_beq (by simpa [exactCore] using tie)
    exact Nat.le_antisymm (subset_le xHi) (eq ▸ subset_le loX)
  split at yes
  · exact (noClique (recordedClique_sound F yes keep)).elim
  split at yes
  · split at yes
    · contradiction
    · exact (checkedEarWordFor_sound (Nat.le_add_right q e) lower upper f F.injective
        (packedGraph lo) keep absent yes).elim
  · split at yes
    · contradiction
    · rename_i s _
      exact (s.rejects h positive F loX xHi correct absent yes).elim

private def cliqueTree {q e lower upper : Nat} (P : CliqueBoxPlan q e lower upper) :
    Nat → Nat → Nat → List Nat → Option (List Nat)
  | 0,_,_,_ => none
  | _,_,_,[] => none
  | fuel+1,lo,hi,tag::rest =>
    if tag<45 then
      (cliqueTree P fuel lo (hi ^^^ 2^tag) rest).bind (fun next =>
        cliqueTree P fuel (lo ||| 2^tag) hi next)
    else if cliqueLeaf P lo hi tag then some rest else none

private def unpackCliqueTags (words : Array Nat) : List Nat :=
  words.toList.flatMap (fun word => (List.range 12).map (fun i => (word >>> (16*i))%65536))

def cliqueCoverage {q e lower upper : Nat} (P : CliqueBoxPlan q e lower upper)
    (lo hi : Nat) (code : Array Nat) : Bool :=
  (cliqueTree P 46 lo hi (unpackCliqueTags code)).isSome

theorem cliqueCoverage_sound {q e lower upper : Nat} (P : CliqueBoxPlan q e lower upper)
    {lo hi : Nat} {tags : Array Nat} (coverage : cliqueCoverage P lo hi tags=true)
    {G : Graph n} (h : MinimalDensityCounterexample G) (positive : 0<q+e)
    {f : Fin (q+e)→Fin n} (F : AttachmentFrame f) {x : Nat}
    (loX : packedSubset lo x) (xHi : packedSubset x hi)
    (correct : ∀ i j, packedGraph x i j=true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered q e P.spine x) (present : earEndsPresent (q:=q) x P.first P.last=true)
    (noClique : ¬G.ContainsClique (q+1))
    (absent : NoEarAtLengths G (fun i : Fin q => f (i.castAdd e)) lower upper) :
    ∃ t, packedSubset x t ∧ P.accepted t=true ∧ (P.exactCore=true → x=t) := by
  have walk {fuel lo hi : Nat} {tags final : List Nat}
      (yes : cliqueTree P fuel lo hi tags=some final)
      (lower : packedSubset lo x) (upper : packedSubset x hi) :
      ∃ t, packedSubset x t ∧ P.accepted t=true ∧ (P.exactCore=true → x=t) := by
    induction fuel generalizing lo hi tags final with
    | zero => simp [cliqueTree] at yes
    | succ fuel ih =>
      cases tags with
      | nil => simp [cliqueTree] at yes
      | cons tag rest =>
        simp only [cliqueTree] at yes
        split at yes
        · cases left : cliqueTree P fuel lo (hi ^^^ 2^tag) rest with
          | none => simp [left] at yes
          | some k =>
            rcases regionSplit lower upper tag with a|b
            · exact ih left lower a
            · exact ih (by simpa [left] using yes) b upper
        · split at yes
          · rename_i really
            exact cliqueLeaf_sound P h positive F lower upper correct sorted present noClique absent really
          · contradiction
  unfold cliqueCoverage at coverage
  cases returns : cliqueTree P 46 lo hi (unpackCliqueTags tags) with
  | none => simp [returns] at coverage
  | some k => exact walk returns loX xHi


/-- Compact arithmetic fields used frequently during interval coverage.
The independently checked path certificates are consulted only in the
soundness proof at the selected leaf. -/
structure CliqueSeedSummary (m : Nat) where
  core : Nat
  kind : Nat
  labels : Profile m
  edges : Nat
  deriving DecidableEq

def CliqueBoxSeed.summary {m q l u : Nat} {wide : q≤m}
    (w : CliqueBoxSeed m q l u wide) : CliqueSeedSummary m :=
  ⟨w.report.core,w.report.kind,w.report.selected,w.edges⟩

def checkSeedIndex {q e l u : Nat} (P : CliqueBoxPlan q e l u)
    (index : Array (CliqueSeedSummary (q+e))) : Bool :=
  (List.range index.size).all (fun i =>
    decide (index[i]? = (P.seeds[i]?).map CliqueBoxSeed.summary))

private def indexedCliqueLeaf {q e lower upper : Nat} (P : CliqueBoxPlan q e lower upper)
    (index : Array (CliqueSeedSummary (q+e))) (lo hi tag : Nat) : Bool :=
  if tag<4096 then cliqueLeaf P lo hi tag
  else match index[tag-4096]? with
    | none => false
    | some s => (s.core &&& lo == s.core) &&
        s.labels.all (cheapDegreeUnderNine hi) &&
        (s.kind==2 || decide (cheapEdgeCount (q+e) hi≤s.edges))

private theorem indexedCliqueLeaf_sound {q e lower upper : Nat} (P : CliqueBoxPlan q e lower upper)
    (index : Array (CliqueSeedSummary (q+e))) (indexOK : checkSeedIndex P index=true)
    {G : Graph n} (h : MinimalDensityCounterexample G) (positive : 0<q+e)
    {f : Fin (q+e)→Fin n} (F : AttachmentFrame f) {x lo hi tag : Nat}
    (loX : packedSubset lo x) (xHi : packedSubset x hi)
    (correct : ∀ i j, packedGraph x i j=true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered q e P.spine x) (present : earEndsPresent (q:=q) x P.first P.last=true)
    (noClique : ¬G.ContainsClique (q+1))
    (absent : NoEarAtLengths G (fun i : Fin q => f (i.castAdd e)) lower upper)
    (yes : indexedCliqueLeaf P index lo hi tag=true) :
    ∃ t, packedSubset x t ∧ P.accepted t=true ∧ (P.exactCore=true → x=t) := by
  apply cliqueLeaf_sound P h positive F loX xHi correct sorted present noClique absent
  unfold indexedCliqueLeaf at yes
  split at yes
  · exact yes
  rename_i large
  unfold cliqueLeaf
  have t45 : tag≠45 := by omega
  have t46 : tag≠46 := by omega
  have t47 : tag≠47 := by omega
  have t1072 : ¬tag<1072 := by omega
  simp only [t45,t46,t47,t1072,large,ite_false]
  cases row : index[tag-4096]? with
  | none => simp [row] at yes
  | some data =>
    have small : tag-4096<index.size := by
      apply Classical.byContradiction
      intro nope
      simp [Array.getElem?_eq_none_iff.mpr (by omega : index.size≤tag-4096)] at row
    have pair := of_decide_eq_true (List.all_eq_true.mp indexOK _ (List.mem_range.mpr small))
    cases seed : P.seeds[tag-4096]? with
    | none => simp [seed,row] at pair
    | some cert =>
      have same : data=cert.summary := by simpa [seed,row] using pair
      simpa only [row,same,CliqueBoxSeed.summary,CliqueBoxSeed.covers] using yes

private def indexedCliqueTree {q e lower upper : Nat} (P : CliqueBoxPlan q e lower upper)
    (index : Array (CliqueSeedSummary (q+e))) :
    Nat → Nat → Nat → List Nat → Option (List Nat)
  | 0,_,_,_ => none
  | _,_,_,[] => none
  | fuel+1,lo,hi,tag::rest =>
    if tag<45 then
      (indexedCliqueTree P index fuel lo (hi ^^^ 2^tag) rest).bind (fun next =>
        indexedCliqueTree P index fuel (lo ||| 2^tag) hi next)
    else if indexedCliqueLeaf P index lo hi tag then some rest else none

def indexedCliqueCoverage {q e lower upper : Nat} (P : CliqueBoxPlan q e lower upper)
    (index : Array (CliqueSeedSummary (q+e))) (lo hi : Nat) (code : Array Nat) : Bool :=
  (indexedCliqueTree P index 46 lo hi (unpackCliqueTags code)).isSome

theorem indexedCliqueCoverage_sound {q e lower upper : Nat} (P : CliqueBoxPlan q e lower upper)
    (index : Array (CliqueSeedSummary (q+e))) (indexOK : checkSeedIndex P index=true)
    {lo hi : Nat} {tags : Array Nat} (coverage : indexedCliqueCoverage P index lo hi tags=true)
    {G : Graph n} (h : MinimalDensityCounterexample G) (positive : 0<q+e)
    {f : Fin (q+e)→Fin n} (F : AttachmentFrame f) {x : Nat}
    (loX : packedSubset lo x) (xHi : packedSubset x hi)
    (correct : ∀ i j, packedGraph x i j=true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered q e P.spine x) (present : earEndsPresent (q:=q) x P.first P.last=true)
    (noClique : ¬G.ContainsClique (q+1))
    (absent : NoEarAtLengths G (fun i : Fin q => f (i.castAdd e)) lower upper) :
    ∃ t, packedSubset x t ∧ P.accepted t=true ∧ (P.exactCore=true → x=t) := by
  have walk {fuel lo hi : Nat} {tags final : List Nat}
      (yes : indexedCliqueTree P index fuel lo hi tags=some final)
      (lower : packedSubset lo x) (upper : packedSubset x hi) :
      ∃ t, packedSubset x t ∧ P.accepted t=true ∧ (P.exactCore=true → x=t) := by
    induction fuel generalizing lo hi tags final with
    | zero => simp [indexedCliqueTree] at yes
    | succ fuel ih =>
      cases tags with
      | nil => simp [indexedCliqueTree] at yes
      | cons tag rest =>
        simp only [indexedCliqueTree] at yes
        split at yes
        · cases left : indexedCliqueTree P index fuel lo (hi ^^^ 2^tag) rest with
          | none => simp [left] at yes
          | some k =>
            rcases regionSplit lower upper tag with a|b
            · exact ih left lower a
            · exact ih (by simpa [left] using yes) b upper
        · split at yes
          · rename_i really
            exact indexedCliqueLeaf_sound P index indexOK h positive F lower upper correct sorted present noClique absent really
          · contradiction
  unfold indexedCliqueCoverage at coverage
  cases returns : indexedCliqueTree P index 46 lo hi (unpackCliqueTags tags) with
  | none => simp [returns] at coverage
  | some k => exact walk returns loX xHi

end RamseyC11.CliqueProfiles

namespace RamseyC11.CliqueProfiles

/-- Both added vertices may only meet the original core at the centre. -/
def checkedCentralProfiles {m : Nat} (core : Nat) (centre y z : Fin m) : Bool :=
  (List.finRange m).all (fun i =>
    if i.val<y.val ∧ i≠centre then !packedGraph core y i && !packedGraph core z i else true)

theorem checkedCentralProfiles_sound {m : Nat} {core upper : Nat} {centre y z : Fin m}
    (covered : RamseyC11.K6EarCores.packedSubset core upper)
    (check : checkedCentralProfiles upper centre y z=true)
    {i : Fin m} (small : i.val<y.val) (away : i≠centre) :
    packedGraph core y i=false ∧ packedGraph core z i=false := by
  have ok := List.all_eq_true.mp check i (List.mem_finRange _)
  rw [if_pos ⟨small,away⟩] at ok
  have parts := Bool.and_eq_true_iff.mp ok
  exact ⟨Bool.eq_false_iff.mpr (fun e => by
    have edge := packedGraph_mono covered e
    simp [edge] at parts),
    Bool.eq_false_iff.mpr (fun e => by
      have edge := packedGraph_mono covered e
      simp [edge] at parts)⟩

end RamseyC11.CliqueProfiles
