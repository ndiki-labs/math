module
public meta import Lean.PrivateName
import all C8PentagonPair

/-! Christian Hissibini, private. A maximal collection of disjoint pentagons
controls the edges between all its members and leaves a pentagon-free remainder. -/
namespace Erdos556External.C8PentagonPacking
open Erdos556 RamseyC9 ExteriorBlockReduction C8PentagonPair
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

def Separate {n : Nat} {G : Graph n} (P Q : Pentagon G) : Prop :=
  ∀ i j,P.vertex i≠Q.vertex j

def PackAt {n : Nat} (G : Graph n) (p : Nat) : Prop :=
  ∃ ps : List (Pentagon G),ps.length=p ∧ ps.Pairwise Separate

def MaximalPack {n : Nat} (G : Graph n) (p : Nat) : Prop :=
  PackAt G p ∧ ∀ q,PackAt G q → q≤p

def packed {n : Nat} {G : Graph n} (ps : List (Pentagon G)) : List (Fin n) :=
  ps.flatMap Pentagon.list

private theorem packedLength {n : Nat} {G : Graph n} (ps : List (Pentagon G)) :
    (packed ps).length=5*ps.length := by
  induction ps with
  | nil => rfl
  | cons P qs ih =>
    simp only [packed,List.flatMap_cons,List.length_append,P.length,List.length_cons]
    change (packed qs).length=5*qs.length at ih
    change 5+(packed qs).length=5*(qs.length+1)
    omega

private theorem packedNodup {n : Nat} {G : Graph n} (ps : List (Pentagon G))
    (pairs : ps.Pairwise Separate) : (packed ps).Nodup := by
  induction ps with
  | nil => simp [packed]
  | cons P qs ih =>
    obtain ⟨separated,rest⟩ := List.pairwise_cons.mp pairs
    apply List.nodup_append.mpr
    exact ⟨P.nodup,ih rest,by
      intro a inP b inQs e
      obtain ⟨i,_,labelA⟩ := List.mem_map.mp inP
      obtain ⟨Q,mem,inQ⟩ := List.mem_flatMap.mp inQs
      obtain ⟨j,_,labelB⟩ := List.mem_map.mp inQ
      exact separated Q mem i j (labelA.trans (e.trans labelB.symm))⟩

private theorem packFits {n p : Nat} (G : Graph n) (h : PackAt G p) : 5*p≤n := by
  obtain ⟨ps,size,sep⟩ := h
  have cap := (packedNodup ps sep).length_le_of_subset
    (show packed ps⊆List.finRange n from fun x _=>List.mem_finRange x)
  rwa [packedLength,size,List.length_finRange] at cap

theorem maximal_exists {n : Nat} (G : Graph n) (has : ContainsExact G 5) :
    ∃ p,1≤p ∧ MaximalPack G p := by
  obtain ⟨f,injective,cycle⟩ := has
  have one : PackAt G 1 := ⟨[⟨f,injective,cycle⟩],rfl,by simp⟩
  obtain ⟨p,⟨positive,h⟩,maximal⟩ :=
    exists_maximal_nat_of_bound (fun i=>1 ≤ i ∧ PackAt G i) n ⟨1,by decide,one⟩
      (by intro i yes; have fit := packFits G yes.2; omega)
  refine ⟨p,positive,h,?_⟩
  intro q qPack
  by_cases zero : q=0
  · omega
  exact maximal q ⟨by omega,qPack⟩

private theorem degreePacked {n : Nat} {G : Graph n} (noTriangle : ¬ContainsExact G 3)
    (ps : List (Pentagon G)) (v : Fin n) : G.degreeIn (packed ps) v≤2*ps.length := by
  induction ps with
  | nil => simp [packed,Graph.degreeIn]
  | cons P qs ih =>
    change G.degreeIn (P.list ++ packed qs) v≤2*(qs.length+1)
    rw [Graph.degreeIn_append]
    have each := contacts G P noTriangle v
    omega

private theorem sum_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun a=>f a+g a)).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

private theorem crossPacked {n : Nat} {G : Graph n}
    (noTriangle : ¬ContainsExact G 3) (noOctagon : ¬ContainsExact G 8)
    (P : Pentagon G) (ps : List (Pentagon G)) (sep : ∀ Q∈ps,Separate P Q) :
    (P.list.map (G.degreeIn (packed ps))).sum≤4*ps.length := by
  induction ps with
  | nil =>
    have zero := CutEdgeBudget.row_sum_le P.list (G.degreeIn []) 0 (by intro v _;rfl)
    simpa [packed] using zero
  | cons Q qs ih =>
    have first := crossing G P Q (sep Q (by simp)) noTriangle noOctagon
    have rest := ih (fun R mem=>sep R (List.mem_cons_of_mem _ mem))
    change (P.list.map (fun v=>G.degreeIn (Q.list ++ packed qs) v)).sum ≤ 4*(qs.length+1)
    simp only [Graph.degreeIn_append]
    rw [sum_add]
    omega

def internalCharge : Nat → Nat
  | 0 => 0
  | k+1 => internalCharge k+5+4*k

private theorem internalPacked {n : Nat} {G : Graph n}
    (noTriangle : ¬ContainsExact G 3) (noOctagon : ¬ContainsExact G 8)
    (ps : List (Pentagon G)) (sep : ps.Pairwise Separate) :
    G.edgeCountIn (packed ps) ≤ internalCharge ps.length := by
  induction ps with
  | nil => simp [packed,internalCharge,Graph.edgeCountIn]
  | cons P qs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sep
    have capP := inside G P noTriangle
    have capRest := ih tail
    have capCross := crossPacked noTriangle noOctagon P qs first
    change G.edgeCountIn (P.list ++ packed qs) ≤ internalCharge (qs.length+1)
    rw [Graph.edgeCountIn_append,internalCharge]
    omega

def pressure (n p : Nat) : Nat :=
  internalCharge p+2*p*(n-5*p)+C8BipartiteCaps.cap (n-5*p)

macro "oddGirthCertified%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8OddGirthBudget h.getId))

private theorem remainderCap {n : Nat} (G : Graph n) (hi : n≤24)
    (noTriangle : ¬ContainsExact G 3) (noPentagon : ¬ContainsExact G 5)
    (noOctagon : ¬ContainsExact G 8) : G.edgeCount≤C8BipartiteCaps.cap n := by
  apply (oddGirthCertified% Erdos556External.C8OddGirthBudget.small_cap) true n hi G _ noOctagon
  intro k minLen odd occurs
  change 7≤k
  by_contra cheap
  have candidates : k=3 ∨ k=5 := by omega
  rcases candidates with rfl|rfl
  · exact noTriangle occurs
  exact noPentagon occurs

theorem edge_cap_with {n p : Nat} (G : Graph n) (hi : n≤29) (positive : 1≤p)
    (maximal : MaximalPack G p) (noTriangle : ¬ContainsExact G 3)
    (noOctagon : ¬ContainsExact G 8) (fee : Nat → Nat → Nat)
    (outsideFee : ∀ (ps : List (Pentagon G)) (xs : List (Fin n)),ps.Pairwise Separate →
      xs.Nodup → (∀ x∈xs,x∉packed ps) →
      (xs.map (G.degreeIn (packed ps))).sum ≤ fee ps.length xs.length) :
    G.edgeCount ≤ internalCharge p+fee p (n-5*p)+C8BipartiteCaps.cap (n-5*p) := by
  classical
  obtain ⟨⟨ps,size,sep⟩,maxLen⟩ := maximal
  let rest := (List.finRange n).filter (fun x=>decide (x∉packed ps))
  let label (i : Fin rest.length) : Fin n := rest[i.val]
  let H := G.induced label
  have insideOut (x : Fin n) : x∈rest ↔ x∉packed ps := by simp [rest]
  have nd : rest.Nodup := (List.nodup_finRange _).filter _
  have together : (rest ++ packed ps).Nodup := List.nodup_append.mpr
    ⟨nd,packedNodup ps sep,fun a ar b br e=>(insideOut a).mp ar (e.symm ▸ br)⟩
  have perm : (List.finRange n).Perm (rest ++ packed ps) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _) together).mpr
    intro x
    refine ⟨fun _ => List.mem_append.mpr ?_,fun _=>List.mem_finRange x⟩
    by_cases place : x∈packed ps
    · exact Or.inr place
    exact Or.inl ((insideOut x).mpr place)
  have count := perm.length_eq
  rw [List.length_finRange,List.length_append,packedLength,size] at count
  have room : rest.length≤24 := by omega
  have labelInj : Function.Injective label :=
    fun i j e=>Fin.ext (nd.eq_of_getElem_eq i.isLt j.isLt e)
  have indexed : (List.finRange rest.length).map label=rest := by
    apply List.ext_getElem
    · simp
    intro i h₁ h₂
    simp only [List.getElem_map,List.getElem_finRange,label,Fin.val_cast]
  have noPentagon : ¬ContainsExact H 5 := by
    rintro ⟨q,once,rim⟩
    let Q : Pentagon G := ⟨label ∘ q,labelInj.comp once,rim⟩
    have separated (P : Pentagon G) (mem : P∈ps) : Separate Q P := by
      intro i j clash
      have there : Q.vertex i∈rest := List.getElem_mem (l:=rest) (q i).isLt
      have inPack : P.vertex j∈packed ps :=
        List.mem_flatMap.mpr ⟨P,mem,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩
      exact (insideOut _).mp there (clash.symm ▸ inPack)
    have bigger : PackAt G (p+1) := ⟨Q::ps,by simp [size],List.pairwise_cons.mpr ⟨separated,sep⟩⟩
    have limit := maxLen _ bigger
    omega
  have capH := remainderCap H room (fun h=>noTriangle (exact_cycle_of_induced G label labelInj h))
    noPentagon (fun h=>noOctagon (exact_cycle_of_induced G label labelInj h))
  have restEdges : H.edgeCount=G.edgeCountIn rest := by
    rw [←H.edgeCountIn_finRange,Graph.edgeCountIn_induced,indexed]
  have capInside := internalPacked noTriangle noOctagon ps sep
  rw [size] at capInside
  have outsideCap := outsideFee ps rest sep nd (fun x mem=>(insideOut x).mp mem)
  rw [size] at outsideCap
  have main := G.edgeCountIn_perm perm
  rw [Graph.edgeCountIn_finRange,Graph.edgeCountIn_append] at main
  rw [restEdges] at capH
  have countRest : rest.length=n-5*p := by omega
  rw [countRest] at outsideCap capH
  omega

theorem edge_cap {n p : Nat} (G : Graph n) (hi : n≤29) (positive : 1≤p)
    (maximal : MaximalPack G p) (noTriangle : ¬ContainsExact G 3)
    (noOctagon : ¬ContainsExact G 8) : G.edgeCount≤pressure n p := by
  apply edge_cap_with G hi positive maximal noTriangle noOctagon (fun k m=>2*k*m)
  intro ps xs _ _ _
  simpa [Nat.mul_comm] using
    CutEdgeBudget.row_sum_le xs (G.degreeIn (packed ps)) (2*ps.length)
      (fun v _=>degreePacked noTriangle ps v)

theorem pruned {n p : Nat} (lo : 24≤n) (hi : n≤29) (positive : 1≤p)
    (fits : 5*p≤n) (dense : 4*n+20≤pressure n p) :
    (n=26 ∧ p=2) ∨ (27≤n ∧ p≤3) := by
  have finite : ∀ (n : Fin 30) (p : Fin 6),24≤n.val → 1≤p.val → 5*p.val≤n.val →
      4*n.val+20≤pressure n.val p.val →
      (n.val=26 ∧ p.val=2) ∨ (27≤n.val ∧ p.val≤3) := by decide +kernel
  exact finite ⟨n,by omega⟩ ⟨p,by omega⟩ lo positive fits dense

structure Remaining : Prop where
  triangle : ∀ n (G : Graph n),22≤n → n≤29 → G.IsTwoConnected →
    (∀ x,5≤G.degreeIn (List.finRange n) x) → 4*n+20≤G.edgeCount →
    ContainsExact G 3 → ContainsExact G 8
  latePack : ∀ n p (G : Graph n),n≤29 → G.IsTwoConnected →
    (∀ x,5≤G.degreeIn (List.finRange n) x) → 4*n+20≤G.edgeCount →
    ¬ContainsExact G 3 → MaximalPack G p →
    (n=26 ∧ p=2) ∨ (27≤n ∧ 1≤p ∧ p≤3) → ContainsExact G 8

theorem ramsey_from_triangle_and_late_packs (remaining : Remaining) : RamseyProperty 8 29 := by
  apply C8OrderTwentyOne.ramsey_from_late_triangle_and_late_pentagon
  refine ⟨remaining.triangle,?_⟩
  intro n G low hi linked floor dense nt pent
  by_contra absent
  obtain ⟨p,positive,maximal⟩ := maximal_exists G pent
  have bounds := edge_cap G hi positive maximal nt absent
  have possible := pruned low hi positive (packFits G maximal.1) (dense.trans bounds)
  apply absent
  apply remaining.latePack n p G hi linked floor dense nt maximal
  exact possible.elim Or.inl (fun ⟨lo,roof⟩=>Or.inr ⟨lo,positive,roof⟩)

#print axioms edge_cap
#print axioms ramsey_from_triangle_and_late_packs
end Erdos556External.C8PentagonPacking
