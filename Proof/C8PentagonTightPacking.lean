module
public meta import Lean.PrivateName
import all C8PentagonDoubleHits

/-! Christian Hissibini, private. Charge each exterior double-hit pair
at most once across an actual maximal packing of disjoint pentagons. -/
namespace Erdos556External.C8PentagonTightPacking
open Erdos556 RamseyC9 ExteriorBlockReduction C8PentagonPair C8PentagonPacking
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096
universe u

private noncomputable def hit {n : Nat} {G : Graph n} (P : Pentagon G) (v : Fin n) : Nat :=
  if G.degreeIn P.list v=2 then 1 else 0

private noncomputable def strong {n : Nat} {G : Graph n} (ps : List (Pentagon G)) (v : Fin n) : Nat :=
  (ps.map (fun P=>hit P v)).sum

private noncomputable def paired {n : Nat} {G : Graph n} (ps : List (Pentagon G)) (v : Fin n) : Nat :=
  match ps with
  | [] => 0
  | P::qs => hit P v*strong qs v+paired qs v

private def pairCount : Nat → Nat
  | 0 => 0
  | k+1 => pairCount k+k

private theorem sum_add {α : Type u} (xs : List α) (f g : α → Nat) :
    (xs.map (fun a=>f a+g a)).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

private theorem sum_const {α : Type u} (xs : List α) (k : Nat) :
    (xs.map (fun _=>k)).sum=k*xs.length := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.mul_add,Nat.mul_one]
    omega

private theorem sum_mono {α : Type u} (xs : List α) (f g : α → Nat)
    (pointwise : ∀ x∈xs,f x≤g x) : (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    exact Nat.add_le_add (pointwise a (by simp))
      (ih (fun x h=>pointwise x (List.mem_cons_of_mem _ h)))

private theorem strongPair {n : Nat} {G : Graph n} (ps : List (Pentagon G)) (v : Fin n) :
    strong ps v≤1+paired ps v := by
  induction ps with
  | nil => simp [strong,paired]
  | cons P qs ih =>
    change hit P v+strong qs v≤1+(hit P v*strong qs v+paired qs v)
    by_cases hp : G.degreeIn P.list v=2
    · simp [hit,hp]
    simpa [hit,hp] using ih

private theorem degreeStrong {n : Nat} {G : Graph n} (noTriangle : ¬ContainsExact G 3)
    (ps : List (Pentagon G)) (v : Fin n) : G.degreeIn (packed ps) v≤ps.length+strong ps v := by
  induction ps with
  | nil => simp [packed,strong,Graph.degreeIn]
  | cons P qs ih =>
    have small := contacts G P noTriangle v
    have base : G.degreeIn P.list v≤1+hit P v := by
      by_cases full : G.degreeIn P.list v=2
      · simp [hit,full]
      simp [hit,full]
      omega
    change G.degreeIn (P.list++packed qs) v≤qs.length+1+(hit P v+strong qs v)
    rw [Graph.degreeIn_append]
    omega

private theorem onePair {n : Nat} {G : Graph n}
    (nt : ¬ContainsExact G 3) (ne : ¬ContainsExact G 8)
    (P Q : Pentagon G) (apart : Separate P Q) (xs : List (Fin n)) (nd : xs.Nodup)
    (away : ∀ x∈xs,x∉P.list ∧ x∉Q.list) :
    (xs.map (fun v=>hit P v*hit Q v)).sum≤1 := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    have ndTail := (List.nodup_cons.mp nd).2
    have awayTail (v : Fin n) (mem : v∈tail) := away v (List.mem_cons_of_mem _ mem)
    by_cases full : G.degreeIn P.list x=2 ∧ G.degreeIn Q.list x=2
    · have zero : (tail.map (fun v=>hit P v*hit Q v)).sum≤0 := by
        apply (sum_mono tail _ (fun _=>0) ?_).trans
        · rw [sum_const,Nat.zero_mul]
        intro y mem
        by_cases other : G.degreeIn P.list y=2 ∧ G.degreeIn Q.list y=2
        · have awayX := away x (by simp)
          have awayY := awayTail y mem
          have same := C8PentagonDoubleHits.unique G P Q apart nt ne
            awayX.1 awayX.2 awayY.1 awayY.2 full.1 full.2 other.1 other.2
          exact False.elim ((List.nodup_cons.mp nd).1 (same.symm ▸ mem))
        by_cases a : G.degreeIn P.list y=2
        · have b : G.degreeIn Q.list y≠2 := fun eq=>other ⟨a,eq⟩
          simp [hit,b]
        simp [hit,a]
      simp only [List.map_cons,List.sum_cons]
      have head : hit P x*hit Q x=1 := by simp [hit,full.1,full.2]
      omega
    have head : hit P x*hit Q x=0 := by
      by_cases a : G.degreeIn P.list x=2
      · have b : G.degreeIn Q.list x≠2 := fun eq=>full ⟨a,eq⟩
        simp [hit,b]
      simp [hit,a]
    simpa only [List.map_cons,List.sum_cons,head,Nat.zero_add] using ih ndTail awayTail

private theorem oneRow {n : Nat} {G : Graph n}
    (nt : ¬ContainsExact G 3) (ne : ¬ContainsExact G 8)
    (P : Pentagon G) (qs : List (Pentagon G)) (apart : ∀ Q∈qs,Separate P Q)
    (xs : List (Fin n)) (nd : xs.Nodup)
    (awayP : ∀ x∈xs,x∉P.list) (awayRest : ∀ Q∈qs,∀ x∈xs,x∉Q.list) :
    (xs.map (fun v=>hit P v*strong qs v)).sum≤qs.length := by
  induction qs with
  | nil => simp [strong,sum_const]
  | cons Q tail ih =>
    have head := onePair nt ne P Q (apart Q (by simp)) xs nd
      (fun y mem=>⟨awayP y mem,awayRest Q (by simp) y mem⟩)
    have rest := ih (fun R mem=>apart R (List.mem_cons_of_mem _ mem))
      (fun R mem=>awayRest R (List.mem_cons_of_mem _ mem))
    change (xs.map (fun v=>hit P v*(hit Q v+strong tail v))).sum≤tail.length+1
    simp only [Nat.mul_add]
    rw [sum_add]
    omega

private theorem allRows {n : Nat} {G : Graph n}
    (nt : ¬ContainsExact G 3) (ne : ¬ContainsExact G 8)
    (ps : List (Pentagon G)) (apart : ps.Pairwise Separate)
    (xs : List (Fin n)) (nd : xs.Nodup)
    (outside : ∀ P∈ps,∀ x∈xs,x∉P.list) :
    (xs.map (paired ps)).sum≤pairCount ps.length := by
  induction ps with
  | nil =>
    change (xs.map (fun _=>0)).sum≤0
    rw [sum_const,Nat.zero_mul]
  | cons P qs ih =>
    obtain ⟨sep,sepRest⟩ := List.pairwise_cons.mp apart
    have pair := oneRow nt ne P qs sep xs nd (outside P (by simp))
      (fun R mem=>outside R (List.mem_cons_of_mem _ mem))
    have rest := ih sepRest (fun R mem=>outside R (List.mem_cons_of_mem _ mem))
    change (xs.map (fun v=>hit P v*strong qs v+paired qs v)).sum≤pairCount qs.length+qs.length
    rw [sum_add]
    omega

private def fee (p r : Nat) : Nat := (p+1)*r+pairCount p

private theorem tightFee {n : Nat} {G : Graph n}
    (nt : ¬ContainsExact G 3) (ne : ¬ContainsExact G 8)
    (ps : List (Pentagon G)) (xs : List (Fin n)) (sep : ps.Pairwise Separate)
    (nd : xs.Nodup) (away : ∀ x∈xs,x∉packed ps) :
    (xs.map (G.degreeIn (packed ps))).sum≤fee ps.length xs.length := by
  have rows := allRows nt ne ps sep xs nd (by
    intro P inPack x inExterior onP
    exact away x inExterior (List.mem_flatMap.mpr ⟨P,inPack,onP⟩))
  have every := sum_mono xs (G.degreeIn (packed ps)) (fun v=>(ps.length+1)+paired ps v) (by
    intro v _
    have d := degreeStrong nt ps v
    have strongPay := strongPair ps v
    omega)
  rw [sum_add,sum_const] at every
  exact every.trans (Nat.add_le_add_left rows _)

def pressure (n p : Nat) : Nat :=
  internalCharge p+fee p (n-5*p)+C8BipartiteCaps.cap (n-5*p)

theorem edge_cap {n p : Nat} (G : Graph n) (hi : n≤29) (positive : 1≤p)
    (maximal : MaximalPack G p) (noTriangle : ¬ContainsExact G 3)
    (noOctagon : ¬ContainsExact G 8) : G.edgeCount≤pressure n p :=
  edge_cap_with G hi positive maximal noTriangle noOctagon fee (tightFee noTriangle noOctagon)

theorem pruned {n p : Nat} (lo : 24≤n) (hi : n≤29) (positive : 1≤p)
    (fits : 5*p≤n) (dense : 4*n+20≤pressure n p) : 27≤n ∧ p=1 := by
  have finite : ∀ (n : Fin 30) (p : Fin 6),24≤n.val → 1≤p.val → 5*p.val≤n.val →
      4*n.val+20≤pressure n.val p.val → 27≤n.val ∧ p.val=1 := by decide +kernel
  exact finite ⟨n,by omega⟩ ⟨p,by omega⟩ lo positive fits dense

macro "packingCertified%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8PentagonPacking h.getId))

private theorem packFits {n p : Nat} (G : Graph n) (h : PackAt G p) : 5*p≤n := by
  exact (packingCertified% Erdos556External.C8PentagonPacking.packFits) G h

structure Remaining : Prop where
  triangle : ∀ n (G : Graph n),22≤n → n≤29 → G.IsTwoConnected →
    (∀ x,5≤G.degreeIn (List.finRange n) x) → 4*n+20≤G.edgeCount →
    ContainsExact G 3 → ContainsExact G 8
  singlePentagon : ∀ n (G : Graph n),27≤n → n≤29 → G.IsTwoConnected →
    (∀ x,5≤G.degreeIn (List.finRange n) x) → 4*n+20≤G.edgeCount →
    ¬ContainsExact G 3 → MaximalPack G 1 → ContainsExact G 8

theorem ramsey_from_triangle_and_single_late_pentagon (remaining : Remaining) : RamseyProperty 8 29 := by
  apply C8OrderTwentyOne.ramsey_from_late_triangle_and_late_pentagon
  refine ⟨remaining.triangle,?_⟩
  intro n G low hi linked floor dense nt pent
  by_contra absent
  obtain ⟨p,positive,maximal⟩ := maximal_exists G pent
  have bounds := edge_cap G hi positive maximal nt absent
  obtain ⟨late,hp⟩ := pruned low hi positive (packFits G maximal.1) (dense.trans bounds)
  exact absent (remaining.singlePentagon n G late hi linked floor dense nt (hp ▸ maximal))

#print axioms edge_cap
#print axioms ramsey_from_triangle_and_single_late_pentagon
end Erdos556External.C8PentagonTightPacking
