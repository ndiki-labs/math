module
public meta import Lean.PrivateName
import all C8OrderTwentyFive

/-! Christian Hissibini, private. Two exterior neighbours with sufficiently
many rim contacts cannot share an exterior neighbour. -/
namespace Erdos556External.C8Order26Wedges
open RamseyC9 ExteriorBlockReduction C8NearCompleteExterior
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

macro "order26Pick%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8PentagonExteriorBounds h.getId))

macro "order26Near%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8NearCompleteExterior h.getId))

def level (m : Nat) : Nat := (m+2)/3

noncomputable def large {n m : Nat} (G : Graph n) (f : Fin m → Fin n) (out : List (Fin n)) :
    List (Fin n) := out.filter (fun v=>decide (level m≤G.neighbourCountOn f v))

private theorem in_large {n m : Nat} {G : Graph n} {f : Fin m → Fin n} {out : List (Fin n)} {v : Fin n} :
    v∈large G f out ↔ v∈out ∧ level m≤G.neighbourCountOn f v := by simp [large]

private theorem distinct {n : Nat} {G : Graph n} {a b : Fin n} (edge : G.Adj a b) : a≠b :=
  fun h=>G.loopless b (h ▸ edge)

theorem large_count {n m : Nat} (G : Graph n) (f : Fin m → Fin n) (out : List (Fin n)) :
    (large G f out).length=(C8ExteriorProfile.normal (out.map (G.neighbourCountOn f))).countP
      (fun v=>decide (level m≤v)) := by
  rw [(C8ExteriorProfile.normal_perm _).countP_eq,List.countP_map]
  exact List.countP_eq_length_filter.symm

def highCap (r h : Nat) := C8NearCompleteExterior.pairs (r-h)+(r-h)+h/2

theorem high_edges {n m : Nat} (G : Graph n) (f : Fin m → Fin n) (lo : 12≤m)
    (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast (m+1)) (out : List (Fin n)) (nd : out.Nodup)
    (away : ∀ x∈out,∀ i,x≠f i) : G.edgeCountIn out≤highCap out.length (large G f out).length := by
  classical
  let D := large G f out
  let W := out.filter (fun v=>decide (G.neighbourCountOn f v < level m))
  have wMem (v : Fin n) : v∈W ↔ v∈out ∧ G.neighbourCountOn f v < level m := by simp [W]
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
      by_cases high : level m≤G.neighbourCountOn f v
      · exact Or.inr ⟨mem,high⟩
      exact Or.inl ⟨mem,by omega⟩
    rintro (⟨mem,_⟩|⟨mem,_⟩) <;> exact mem
  have limited (v : Fin n) (mem : v∈out) : G.degreeIn D v≤1 := by
    by_contra large
    obtain ⟨a,am,va,_⟩ := (order26Pick% Erdos556External.C8PentagonExteriorBounds.pick)
      G D [] dNd v (by simp only [List.length_nil];omega)
    obtain ⟨b,bm,vb,ba⟩ := (order26Pick% Erdos556External.C8PentagonExteriorBounds.pick)
      G D [a] dNd v (by simp only [List.length_cons,List.length_nil];omega)
    obtain ⟨aIn,aHigh⟩ := in_large.mp am
    obtain ⟨bIn,bHigh⟩ := in_large.mp bm
    have ba' : b≠a := by simpa using ba
    have nodup : [a,v,b].Nodup := by simp [(distinct va).symm,ba'.symm,distinct vb]
    let P := (order26Near% Erdos556External.C8NearCompleteExterior.pathTwo)
      G a v b nodup (G.symmetric va) vb
    have exterior (i : Fin 3) : P.vertex i∈out := by
      change [a,v,b][i.val]∈out
      have subset : [a,v,b]⊆out := by
        intro x xm
        simp only [List.mem_cons,List.not_mem_nil,or_false] at xm
        rcases xm with rfl|rfl|rfl <;> assumption
      exact subset (List.getElem_mem i.isLt)
    have needed : m<2*level m+level m+(2-1) := by unfold level;omega
    have pos : 1≤level m := by unfold level;omega
    exact C8Order23Geometry.prohibit G f (by omega) once rim longest P (by decide) (by omega)
      (fun i j=>away _ (exterior i) j) aHigh bHigh ⟨pos,pos⟩ needed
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

#print axioms high_edges
end Erdos556External.C8Order26Wedges
