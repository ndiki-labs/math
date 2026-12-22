module
import all RamseyC11.FiveClique.Part01

namespace RamseyC11.CliqueProfiles

open RamseyC9

def bitWord : (m : Nat) → (Fin m → Bool) → Nat
  | 0, _ => 0
  | m+1, p => 2*bitWord m (p ∘ Fin.succ) + if p 0 then 1 else 0

theorem bitWord_lt {m : Nat} (p : Fin m → Bool) : bitWord m p < 2^m := by
  induction m with
  | zero => exact Nat.zero_lt_one
  | succ m ih =>
    rw [Nat.pow_succ]
    have h := ih (p ∘ Fin.succ)
    simp only [bitWord]
    split <;> omega

theorem bitWord_bit {m : Nat} (p : Fin m → Bool) (i : Fin m) :
    (bitWord m p).testBit i.val = p i := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    induction i using Fin.cases with
    | zero =>
      change (bitWord (m+1) p).testBit 0 = p 0
      cases h : p 0 <;> simp only [bitWord,Nat.testBit_zero,h,ite_true,Bool.false_eq_true,ite_false]
      · exact decide_eq_false (by omega)
      · exact decide_eq_true (by omega)
    | succ i =>
      change (bitWord (m+1) p).testBit (i.val+1) = _
      rw [← Nat.testBit_div_two]
      have h : bitWord (m+1) p / 2 = bitWord m (p ∘ Fin.succ) := by
        cases e : p 0 <;> simp only [bitWord,e,ite_true,Bool.false_eq_true,ite_false] <;> omega
      rw [h]
      exact ih _ _

def pairBit {m : Nat} (i j : Fin m) : Nat :=
  let k := max i.val j.val
  k*(k-1)/2 + min i.val j.val

def maskPairs (m : Nat) : List (Fin m × Fin m) :=
  (List.finRange m).flatMap (fun j => ((List.finRange m).take j.val).map (fun i => (i,j)))

def packedGraph (mask : Nat) (i j : Fin m) : Bool :=
  decide (i ≠ j) && mask.testBit (pairBit i j)

theorem packedGraph_flip (mask : Nat) (i j : Fin m) :
    packedGraph mask j i = packedGraph mask i j := by
  simp only [packedGraph,pairBit,Nat.max_comm j.val i.val,Nat.min_comm j.val i.val]
  by_cases eq : i = j
  · simp [eq]
  · simp [eq,Ne.symm eq]

def graphWord (m : Nat) (edge : Fin m → Fin m → Bool) : Nat :=
  bitWord (maskPairs m).length (fun i => edge (inList (maskPairs m) i).1 (inList (maskPairs m) i).2)

theorem graphWord_correct {m : Nat} (edge : Fin m → Fin m → Bool)
    (symm : ∀ i j, edge j i = edge i j) (none : ∀ i, edge i i = false)
    (slots : ∀ i j : Fin m, i.val < j.val → (maskPairs m)[pairBit i j]? = some (i,j))
    (i j : Fin m) : packedGraph (graphWord m edge) i j = edge i j := by
  have ordered (u v : Fin m) (lt : u.val < v.val) : packedGraph (graphWord m edge) u v = edge u v := by
    obtain ⟨idx,atIdx⟩ := List.getElem?_eq_some_iff.mp (slots u v lt)
    have loc : inList (maskPairs m) ⟨pairBit u v,idx⟩ = (u,v) := atIdx
    unfold packedGraph graphWord
    have ne : u ≠ v := fun e => (Nat.ne_of_lt lt) (congrArg Fin.val e)
    rw [decide_eq_true ne,Bool.true_and]
    rw [show pairBit u v = (⟨pairBit u v,idx⟩ : Fin (maskPairs m).length).val from rfl,bitWord_bit,loc]
  rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
  · exact ordered i j lt
  · have same : i = j := Fin.ext eq
    subst j
    simp [packedGraph,none]
  · rw [← packedGraph_flip,ordered j i gt,symm]

private def unpackWord (m : Nat) : Nat → Nat → List (Fin m)
  | 0, _ => []
  | fuel+1, word =>
    if valid : 0 < word%16 ∧ word%16 ≤ m then
      ⟨word%16-1,by omega⟩ :: unpackWord m fuel (word/16)
    else []

private def follows (edge : Fin m → Fin m → Bool) (target : Fin m) :
    List (Fin m) → List (Fin m) → Bool
  | [], _ => false
  | [v], used => !used.contains v && v == target
  | v :: next :: rest, used => (!used.contains v && edge v next) &&
      follows edge target (next :: rest) (v :: used)

private def checkWord (edge : Fin m → Fin m → Bool) (d : Nat) (i j : Fin m) (word : Nat) : Bool :=
  match unpackWord m (d+1) word with
  | [] => false
  | v :: tail => (v == i && tail.length == d) && follows edge j (v :: tail) []

private theorem follows_sound {edge : Fin m → Fin m → Bool} {target : Fin m}
    (v : Fin m) (rest used : List (Fin m))
    (checked : follows edge target (v::rest) used=true) :
    searchPath (edge) (fun w => w == target) rest.length v used=true := by
  induction rest generalizing v used with
  | nil => exact checked
  | cons u rest ih =>
    have parts := Bool.and_eq_true_iff.mp checked
    have step := Bool.and_eq_true_iff.mp parts.1
    apply Bool.and_eq_true_iff.mpr
    refine ⟨step.1,List.any_eq_true.mpr ⟨u,List.mem_finRange _,Bool.and_eq_true_iff.mpr ⟨step.2,?_⟩⟩⟩
    exact ih u (v::used) parts.2

private theorem checkWord_sound {edge : Fin m → Fin m → Bool} {i j : Fin m} {d word : Nat}
    (valid : checkWord edge d i j word = true) :
    searchPath (edge) (fun w => w == j) d i [] = true := by
  cases e : unpackWord m (d+1) word with
  | nil => simp [checkWord,e] at valid
  | cons v tail =>
    simp only [checkWord,e] at valid
    obtain ⟨start,walk⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨atI,len⟩ := Bool.and_eq_true_iff.mp start
    have path := follows_sound v tail [] walk
    rwa [eq_of_beq atI,eq_of_beq len] at path


/-- Positive path witnesses indexed by their length and increasing endpoints. -/
structure PathTable (m : Nat) where
  words : Array Nat
  deriving Inhabited

private def PathTable.word {m : Nat} (T : PathTable m)
    (d : Nat) (i j : Fin m) : Nat :=
  T.words[(9-d)*(m*m)+m*i.val+j.val]?.getD 0

def PathTable.has {m : Nat} (T : PathTable m) (d : Nat) (i j : Fin m) : Bool :=
  if i.val < j.val then T.word d i j != 0
  else if j.val < i.val then T.word d j i != 0 else false

def PathTable.checked {m : Nat} (T : PathTable m) (core : Nat) : Bool :=
  [7,8,9].all (fun d => (List.finRange m).all fun i => (List.finRange m).all fun j =>
    (T.word d i j == 0) || checkWord (packedGraph core) d i j (T.word d i j))

private theorem PathTable.path {G : Graph n} {m : Nat} {f : Fin m→Fin n}
    (inj : Function.Injective f) {T : PathTable m} {core : Nat}
    (keep : ∀ i j, packedGraph core i j = true → G.Adj (f i) (f j))
    (check : T.checked core = true)
    {d : Nat} (len : d∈[7,8,9]) {i j : Fin m} (tested : T.has d i j=true) :
    G.HasPathIn d (f i) (f j) (labelList f) := by
  have one (i j : Fin m) (nz : (T.word d i j != 0) = true) :
      G.HasPathIn d (f i) (f j) (labelList f) := by
    have r := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check d len)
      i (List.mem_finRange i)) j (List.mem_finRange j)
    have ok := (Bool.or_eq_true_iff.mp r).resolve_left (by simpa using nz)
    obtain ⟨k,eq,P,loc⟩ := searchPath_sound f inj keep (fun w => w == j) d i []
      (checkWord_sound ok)
    have same : k=j := eq_of_beq eq
    subst k
    refine ⟨P,fun a => ?_⟩
    obtain ⟨b,_,e⟩ := loc a
    exact e ▸ List.mem_map.mpr ⟨b,List.mem_finRange _,rfl⟩
  unfold PathTable.has at tested
  split at tested
  · exact one _ _ tested
  · split at tested
    · obtain ⟨P,loc⟩ := one _ _ tested
      exact ⟨P.reverse,fun a => loc a.rev⟩
    · contradiction

def PathTable.rules {m : Nat} (T : PathTable m) : ProfileRules m where
  allowed := compatibleSubsets (fun i j => !T.has 9 i j) (List.finRange m)
  blocked P Q d := P.any (fun i => Q.any (fun j => T.has (9-d) j i))

theorem PathTable.no_link {G : Graph n} {m : Nat} {f : Fin m → Fin n}
    (F : AttachmentFrame f) {T : PathTable m} {core : Nat}
    (keep : ∀ i j, packedGraph core i j = true → G.Adj (f i) (f j))
    (check : T.checked core=true) (avoid : ¬ ContainsC11 G)
    {x y : Fin n} {d : Nat} (small : d≤2) (outside : G.HasPathIn d x y F.out)
    {i j : Fin m} (xi : G.Adj x (f i)) (yj : G.Adj y (f j))
    (link : T.has (9-d) j i=true) : False := by
  have diff : i≠j := by
    intro same
    subst j
    simp [PathTable.has] at link
  have eligible : 9-d ∈ [7,8,9] := by
    rcases (show d=0 ∨ d=1 ∨ d=2 by omega) with rfl|rfl|rfl <;> decide
  have inside := T.path F.injective keep check eligible link
  have mem (i : Fin m) : f i∈labelList f := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  obtain ⟨P,stay⟩ := outside
  exact avoid (containsC11_of_exterior_and_interior_paths
    ((List.nodup_finRange m).map _ (fun _ _ ne e => ne (F.injective e)))
    (mem i) (mem j) (fun e => diff (F.injective e)) P
    (fun t h => by
      obtain ⟨k,_,eq⟩ := List.mem_map.mp h
      exact F.fresh _ (stay t) k eq.symm)
    (G.symmetric xi) yj inside (by omega) (by omega))

theorem PathTable.sound {G : Graph n} {m : Nat} {f : Fin m → Fin n}
    (F : AttachmentFrame f) {T : PathTable m} {core : Nat}
    (keep : ∀ i j, packedGraph core i j = true → G.Adj (f i) (f j))
    (check : T.checked core=true) (avoid : ¬ ContainsC11 G) :
    ProfileSound (G:=G) F T.rules := by
  classical
  have forbids {x y : Fin n} {d : Nat} (small : d≤2) (outside : G.HasPathIn d x y F.out)
      (P Q : Profile m) (first : ∀ i∈P, G.Adj x (f i)) (last : ∀ j∈Q, G.Adj y (f j))
      (yes : T.rules.blocked P Q d=true) : False := by
    obtain ⟨i,hi,test⟩ := List.any_eq_true.mp yes
    obtain ⟨j,hj,link⟩ := List.any_eq_true.mp test
    exact T.no_link F keep check avoid small outside (first i hi) (last j hj) link
  refine ⟨?_,?_,?_⟩
  · intro x hx
    apply filter_mem_compatibleSubsets
    intro i _ j _ ei ej
    cases h : T.has 9 i j
    · rfl
    · exact (T.no_link F keep check avoid (d:=0) (by decide)
        ⟨Graph.SimplePath.single G x,fun _ => hx⟩ (of_decide_eq_true ej)
        (of_decide_eq_true ei) h).elim
  · intro x y d small path yes
    exact forbids small path _ _ (fun i hi => (externalProfile_mem f x i).mp hi)
      (fun j hj => (externalProfile_mem f y j).mp hj) yes
  · intro x y d P Q small path first last yes
    exact forbids small path P Q first last yes

theorem incident_floor {G : Graph n} {m : Nat} {f : Fin m → Fin n}
    (h : MinimalDensityCounterexample G) (F : AttachmentFrame f) (positive : 0<m) :
    incidentFloor n m ≤ G.edgeCountIn (labelList f) + F.cut G := by
  have size := F.size
  have rest : F.out.length=n-m := by omega
  have top : G.edgeCountIn F.out ≤ densityBound (max 20 (n-m)) := by
    by_cases large : 20≤F.out.length
    · have e := h.induced_bound (inList F.out) (inList_injective F.out F.nodup) large (by omega)
      rw [induced_list_edge_count,rest] at e
      simpa [Nat.max_eq_right (rest ▸ large)] using e
    · have e := edgeCount_le_cycleFreeEdgeBound (by omega : F.out.length≤30)
        (G := G.induced (inList F.out))
        (fun cycle => h.restrictions.noCycle (containsC11_of_induced _
          (inList_injective F.out F.nodup) cycle))
      rw [induced_list_edge_count] at e
      have cap : ∀ k : Fin 20, cycleFreeEdgeBound k.val≤densityBound 20 := by decide
      have low := cap ⟨F.out.length,by omega⟩
      rw [← rest,Nat.max_eq_left (by omega)]
      exact Nat.le_trans e low
  have split : G.edgeCount = G.edgeCountIn F.out + G.edgeCountIn (labelList f) + F.cut G := by
    rw [← G.edgeCountIn_finRange, G.edgeCountIn_perm F.partition, G.edgeCountIn_append]
    rfl
  have dense := h.dense
  unfold incidentFloor
  omega

/-- Bounds lifted from a certified lower graph on the labels. The
internal degree and edge ceilings apply to the induced host. -/
structure Rejection (m : Nat) where
  core : Nat
  paths : PathTable m
  kind : Nat
  selected : List (Fin m)
  deriving Inhabited

def packedEdges (m code : Nat) : Nat :=
  (edgePairs m).countP (fun p => packedGraph code p.1 p.2)

def packedDegree {m : Nat} (code : Nat) (i : Fin m) : Nat :=
  (List.finRange m).countP (packedGraph code i)

def remainingOrders : List Nat := [29,30,32,33,34,35,36,37,38,39,40,41]

def testIncident (m edges cap deficit : Nat) : Bool :=
  remainingOrders.all (fun n => decide (edges+cap*(n-m)<incidentFloor n m+deficit))

theorem order_mem {G : Graph n} (h : MinimalDensityCounterexample G) : n∈remainingOrders := by
  have range := h.remaining_order
  have finite : ∀ n : Fin 42, (n.val=29 ∨ n.val=30 ∨ (32≤n.val ∧ n.val≤41)) →
      n.val∈remainingOrders := by decide
  exact finite ⟨n,by have := h.orderUpper; omega⟩ range

private def Rejection.pairsFor {m : Nat} (c : Rejection m) (R : ProfileRules m) : Bool :=
  decide c.selected.Nodup && c.selected.all (fun i =>
    c.selected.all (fun j => (i == j) || separated R i j))

def Rejection.budgetFor {m : Nat} (c : Rejection m) (R : ProfileRules m) (edges : Nat) : Bool :=
  if c.kind=1 then testIncident m edges (profileCap R.allowed) 0
  else c.pairsFor R && (
    if c.kind=2 then decide (41-m < (c.selected.map (fun i => 10-capAt R i)).sum)
    else testIncident m edges (profileCap R.allowed) (c.selected.map (minDeficitAt R)).sum)

abbrev Rejection.budget {m : Nat} (c : Rejection m) (edges : Nat) : Bool :=
  c.budgetFor c.paths.rules edges

theorem Rejection.excludedUsing {G : Graph n} (h : MinimalDensityCounterexample G)
    {m : Nat} {f : Fin m → Fin n} (F : AttachmentFrame f) (positive : 0<m)
    (c : Rejection m) {edges : Nat}
    {R : ProfileRules m} (good : ProfileSound (G:=G) F R)
    (coreCap : G.edgeCountIn (labelList f)≤edges)
    (required : ∀ i∈c.selected, G.degreeIn (labelList f) (f i)≤8)
    (budget : c.budgetFor R edges=true) : False := by
  classical
  have cut := incident_floor h F positive
  have size := F.size
  have degree := minimum_degree_nine h
  have exterior : F.out.length=n-m := by omega
  have row (deficit : Nat) (yes : testIncident m edges (profileCap R.allowed) deficit=true) :
      edges+profileCap R.allowed*F.out.length<incidentFloor n m+deficit := by
    rw [exterior]
    exact of_decide_eq_true (List.all_eq_true.mp yes n (order_mem h))
  unfold Rejection.budgetFor at budget
  split at budget
  · have upper := sum_map_le F.out (G.degreeIn (labelList f)) (profileCap R.allowed)
      (fun x hx => by
        rw [← externalProfile_length]
        exact profileCap_ge (good.admitted x hx))
    change F.cut G ≤ profileCap R.allowed*F.out.length at upper
    have strict := row 0 budget
    omega
  obtain ⟨pair,bound⟩ := Bool.and_eq_true_iff.mp budget
  obtain ⟨nd,keys⟩ := Bool.and_eq_true_iff.mp pair
  have disjoint (i : Fin m) (hi : i∈c.selected) (j : Fin m) (hj : j∈c.selected)
      (diff : i≠j) : separated R i j=true :=
    (Bool.or_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp keys i hi) j hj)).resolve_left
      (fun e => diff (eq_of_beq e))
  split at bound
  · exact no_neighbourhood_size_case F h.orderUpper degree good c.selected
      (of_decide_eq_true nd) disjoint required (of_decide_eq_true bound)
  · exact no_deficit_case F degree cut edges coreCap good c.selected (of_decide_eq_true nd)
      disjoint required (row _ bound)

theorem Rejection.excluded {G : Graph n} (h : MinimalDensityCounterexample G)
    {m : Nat} {f : Fin m → Fin n} (F : AttachmentFrame f) (positive : 0<m)
    (c : Rejection m) {edges : Nat}
    (keep : ∀ i j, packedGraph c.core i j=true → G.Adj (f i) (f j))
    (ok : c.paths.checked c.core=true)
    (coreCap : G.edgeCountIn (labelList f)≤edges)
    (required : ∀ i∈c.selected, G.degreeIn (labelList f) (f i)≤8)
    (budget : c.budget edges=true) : False :=
  c.excludedUsing h F positive (c.paths.sound F keep ok h.restrictions.noCycle) coreCap required budget

theorem packed_edge_degree_eq {G : Graph n} {m : Nat} {f : Fin m → Fin n} {code : Nat}
    (correct : ∀ i j, packedGraph code i j=true ↔ G.Adj (f i) (f j)) :
    G.edgeCountIn (labelList f) = packedEdges m code ∧
    ∀ i, G.degreeIn (labelList f) (f i)=packedDegree code i := by
  classical
  constructor
  · unfold labelList
    rw [← G.edgeCountIn_induced f,(G.induced f).edgeCountIn_finRange]
    unfold Graph.edgeCount packedEdges
    apply List.countP_congr
    intro p _
    exact ⟨fun e => (correct _ _).mpr (of_decide_eq_true e),
      fun e => decide_eq_true ((correct _ _).mp e)⟩
  · intro i
    unfold Graph.degreeIn labelList packedDegree
    rw [List.countP_map]
    apply List.countP_congr
    intro j _
    simpa only [Function.comp_apply,decide_eq_true_eq] using (correct i j).symm

end RamseyC11.CliqueProfiles
