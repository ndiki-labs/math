module
public meta import Lean.PrivateName
import all C8SmallExteriorCap

/-! Christian Hissibini, private. Stronger attachment bounds for two
rim orders, and path obstructions for the dense exterior profiles. -/
namespace Erdos556External.C8Order23Geometry
open RamseyC9 ExteriorBlockReduction C8NearCompleteExterior
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

macro "order23Attachment%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8LongestAttachments h.getId))

macro "order23Pick%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8PentagonExteriorBounds h.getId))

macro "order23Near%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8NearCompleteExterior h.getId))

private def compatible {m : Nat} (i j : Fin m) : Bool :=
  !(decide (cycleStep i 1=j ∨ cycleStep j 1=i ∨ cycleStep i 6=j ∨ cycleStep j 6=i))

private theorem noSix12 :
    (order23Attachment% Erdos556External.C8LongestAttachments.possible)
      compatible 12 (List.finRange 12) 6=false := by decide +kernel

private theorem noFive13 :
    (order23Attachment% Erdos556External.C8LongestAttachments.possible)
      compatible 13 (List.finRange 13) 5=false := by decide +kernel

private theorem noSeven16 :
    (order23Attachment% Erdos556External.C8LongestAttachments.possible)
      compatible 16 (List.finRange 16) 7=false := by decide +kernel

private theorem noEight17 :
    (order23Attachment% Erdos556External.C8LongestAttachments.possible)
      compatible 17 (List.finRange 17) 8=false := by decide +kernel

def contactCap (m : Nat) : Nat :=
  if m=12 then 5 else if m=13 then 4 else
  if m=16 then 6 else if m=17 then 7 else C8LongestAttachments.contactCap m

theorem contact_bound {n m : Nat} (G : Graph n) (f : Fin m → Fin n) (lo : 12≤m)
    (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast (m+1)) (avoid : ¬ContainsExact G 8)
    {x : Fin n} (away : ∀ i,x≠f i) : G.neighbourCountOn f x≤contactCap m := by
  classical
  let present (i : Fin m) := decide (G.Adj x (f i))
  have feasible (k : Nat) (many : k≤G.neighbourCountOn f x) :
      (order23Attachment% Erdos556External.C8LongestAttachments.possible)
        compatible m (List.finRange m) k=true := by
    rw [Graph.neighbourCountOn_eq_countP] at many
    apply (order23Attachment% Erdos556External.C8LongestAttachments.possible_of_count)
      compatible present m (List.finRange m) k (by simp) (List.nodup_finRange _) many
    intro i _ j _ _ paidI paidJ
    have a : G.Adj x (f i) := of_decide_eq_true paidI
    have b : G.Adj x (f j) := of_decide_eq_true paidJ
    simp only [compatible,Bool.not_eq_true',decide_eq_false_iff_not]
    intro conflict
    rcases conflict with near|near|far|far
    · exact (order23Attachment% Erdos556External.C8LongestAttachments.noConsecutive)
        G f (by omega) once rim longest away i a (near.symm ▸ b)
    · exact (order23Attachment% Erdos556External.C8LongestAttachments.noConsecutive)
        G f (by omega) once rim longest away j b (near.symm ▸ a)
    · exact (order23Attachment% Erdos556External.C8LongestAttachments.noSix)
        G f (by omega) once rim avoid away i a (far.symm ▸ b)
    exact (order23Attachment% Erdos556External.C8LongestAttachments.noSix)
      G f (by omega) once rim avoid away j b (far.symm ▸ a)
  by_cases twelve : m=12
  · subst m
    by_contra fails
    change ¬G.neighbourCountOn f x≤5 at fails
    have yes := feasible 6 (by omega)
    rw [noSix12] at yes
    contradiction
  by_cases thirteen : m=13
  · subst m
    by_contra fails
    change ¬G.neighbourCountOn f x≤4 at fails
    have yes := feasible 5 (by omega)
    rw [noFive13] at yes
    contradiction
  by_cases sixteen : m=16
  · subst m
    by_contra fails
    change ¬G.neighbourCountOn f x≤6 at fails
    have yes := feasible 7 (by omega)
    rw [noSeven16] at yes
    contradiction
  by_cases seventeen : m=17
  · subst m
    by_contra fails
    change ¬G.neighbourCountOn f x≤7 at fails
    have yes := feasible 8 (by omega)
    rw [noEight17] at yes
    contradiction
  simpa [contactCap,twelve,thirteen,sixteen,seventeen] using
    C8LongestAttachments.bound G f (by omega) once rim longest avoid away

theorem prohibit {n m d : Nat} (G : Graph n) (f : Fin m → Fin n) (lo : 3≤m)
    (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast (m+1)) {a b : Fin n} (P : G.SimplePath d a b)
    (length : 1≤d) (short : d+1≤m) (out : ∀ i j,P.vertex i≠f j)
    {left right : Nat} (aHit : left≤G.neighbourCountOn f a) (bHit : right≤G.neighbourCountOn f b)
    (positive : 1≤left ∧ 1≤right) (bad : m<2*left+right+(d-1)) : False := by
  have bound := G.exterior_path_contacts_bound f lo once rim longest P length short out (by omega) (by omega)
  omega

noncomputable def large {n m : Nat} (G : Graph n) (f : Fin m → Fin n) (out : List (Fin n)) :
    List (Fin n) := out.filter (fun v=>decide (5≤G.neighbourCountOn f v))

private theorem in_large {n m : Nat} {G : Graph n} {f : Fin m → Fin n} {out : List (Fin n)} {v : Fin n} :
    v∈large G f out ↔ v∈out ∧ 5≤G.neighbourCountOn f v := by simp [large]

private theorem distinct {n : Nat} {G : Graph n} {a b : Fin n} (edge : G.Adj a b) : a≠b :=
  fun h=>G.loopless b (h ▸ edge)

theorem large_count {n m : Nat} (G : Graph n) (f : Fin m → Fin n) (out : List (Fin n)) :
    (large G f out).length=(C8ExteriorProfile.normal (out.map (G.neighbourCountOn f))).countP
      (fun v=>decide (5≤v)) := by
  rw [(C8ExteriorProfile.normal_perm _).countP_eq,List.countP_map]
  exact List.countP_eq_length_filter.symm

def highCap (r h : Nat) := C8NearCompleteExterior.pairs (r-h)+(r-h)+h/2

theorem m15_edges {n : Nat} (G : Graph n) (f : Fin 15 → Fin n)
    (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast 16) (out : List (Fin n)) (nd : out.Nodup)
    (away : ∀ x∈out,∀ i,x≠f i) : G.edgeCountIn out≤highCap out.length (large G f out).length := by
  classical
  let D := large G f out
  let W := out.filter (fun v=>decide (G.neighbourCountOn f v<5))
  have wMem (v : Fin n) : v∈W ↔ v∈out ∧ G.neighbourCountOn f v<5 := by simp [W]
  have dNd : D.Nodup := nd.filter _
  have wNd : W.Nodup := nd.filter _
  have perm : out.Perm (W++D) := by
    have together : (W++D).Nodup := List.nodup_append.mpr ⟨wNd,dNd,by
      intro x hx y hy eq
      have small := (wMem x).mp hx
      have large := in_large.mp hy
      change x=y at eq
      rw [←eq] at large
      omega⟩
    apply (List.perm_ext_iff_of_nodup nd together).mpr
    intro v
    rw [List.mem_append,wMem,in_large]
    constructor
    · intro mem
      by_cases high : 5≤G.neighbourCountOn f v
      · exact Or.inr ⟨mem,high⟩
      exact Or.inl ⟨mem,by omega⟩
    rintro (⟨mem,_⟩|⟨mem,_⟩) <;> exact mem
  have limited (v : Fin n) (mem : v∈out) : G.degreeIn D v≤1 := by
    by_contra large
    obtain ⟨a,am,va,_⟩ := (order23Pick% Erdos556External.C8PentagonExteriorBounds.pick)
      G D [] dNd v (by simp only [List.length_nil];omega)
    obtain ⟨b,bm,vb,ba⟩ := (order23Pick% Erdos556External.C8PentagonExteriorBounds.pick)
      G D [a] dNd v (by simp only [List.length_cons,List.length_nil];omega)
    obtain ⟨aIn,aHigh⟩ := in_large.mp am
    obtain ⟨bIn,bHigh⟩ := in_large.mp bm
    have ba' : b≠a := by simpa using ba
    have nodup : [a,v,b].Nodup := by simp [(distinct va).symm,ba'.symm,distinct vb]
    let P := (order23Near% Erdos556External.C8NearCompleteExterior.pathTwo)
      G a v b nodup (G.symmetric va) vb
    have exterior (i : Fin 3) : P.vertex i∈out := by
      change [a,v,b][i.val]∈out
      have subset : [a,v,b]⊆out := by
        intro x xm
        simp only [List.mem_cons,List.not_mem_nil,or_false] at xm
        rcases xm with rfl|rfl|rfl <;> assumption
      exact subset (List.getElem_mem i.isLt)
    exact prohibit G f (by decide) once rim longest P (by decide) (by decide)
      (fun i j=>away _ (exterior i) j) aHigh bHigh (by decide) (by decide)
  have crossPay := CutEdgeBudget.row_sum_le W (G.degreeIn D) 1 (fun x h=>limited x ((wMem x).mp h).1)
  have highPay := CutEdgeBudget.row_sum_le D (G.degreeIn D) 1 (fun x h=>limited x (in_large.mp h).1)
  have identity := G.degree_sum D
  have lowPay := C8NearCompleteExterior.edge_cap G W
  have count := perm.length_eq
  rw [List.length_append] at count
  have lenW : W.length=out.length-D.length := by omega
  have edges := G.edgeCountIn_perm perm
  rw [Graph.edgeCountIn_append] at edges
  rw [lenW] at lowPay crossPay
  change G.edgeCountIn out≤highCap out.length D.length
  unfold highCap
  omega

theorem alongside {n : Nat} (G : Graph n) (xs : List (Fin n)) (nd : xs.Nodup)
    (size : 6≤xs.length) (lost : deficit G xs≤1) {a b : Fin n} (ha : a∈xs) (hb : b∈xs) (ab : a≠b) :
    ∃ P : G.SimplePath 2 a b,∀ i,P.vertex i∈xs := by
  classical
  have da := (order23Near% Erdos556External.C8NearCompleteExterior.degree_from_deficit) G xs ha
  have db := (order23Near% Erdos556External.C8NearCompleteExterior.degree_from_deficit) G xs hb
  obtain ⟨c,cm,ac,bc⟩ : ∃ c∈xs,G.Adj a c ∧ G.Adj b c := by
    by_contra none
    let A := xs.filter (fun x=>decide (G.Adj a x))
    let B := xs.filter (fun x=>decide (G.Adj b x))
    have together : (A++B).Nodup := List.nodup_append.mpr ⟨nd.filter _,nd.filter _,by
      intro x ax y byy eq
      obtain ⟨xm,adjA⟩ := List.mem_filter.mp ax
      obtain ⟨_,adjB⟩ := List.mem_filter.mp byy
      exact none ⟨x,xm,of_decide_eq_true adjA,eq.symm ▸ of_decide_eq_true adjB⟩⟩
    have cap := together.length_le_of_subset (show A++B⊆xs by
      intro v mem
      rcases List.mem_append.mp mem with l|r
      · exact (List.mem_filter.mp l).1
      exact (List.mem_filter.mp r).1)
    rw [List.length_append] at cap
    change (xs.filter (fun x=>decide (G.Adj a x))).length+
      (xs.filter (fun x=>decide (G.Adj b x))).length≤xs.length at cap
    rw [←List.countP_eq_length_filter,←List.countP_eq_length_filter] at cap
    change G.degreeIn xs a+G.degreeIn xs b≤xs.length at cap
    omega
  have distinct : [a,c,b].Nodup := by simp [distinct ac,ab,(distinct bc).symm]
  let P := (order23Near% Erdos556External.C8NearCompleteExterior.pathTwo)
    G a c b distinct ac (G.symmetric bc)
  refine ⟨P,?_⟩
  intro i
  change [a,c,b][i.val]∈xs
  have subset : [a,c,b]⊆xs := by
    intro v mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> assumption
  exact subset (List.getElem_mem i.isLt)

#print axioms contact_bound
#print axioms m15_edges
#print axioms alongside
end Erdos556External.C8Order23Geometry
