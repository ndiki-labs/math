module
public meta import Lean.PrivateName
import all C13SmallCliqueEarGeometry

/-! Christian Hissibini, private. Long minimal returns occupy too much
of a dense block. Count the real remaining edges and the two cuts. -/
namespace Erdos556External.C13SmallCliqueLongEarCap

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13SmallCliqueMarkedBlocks (clique threshold base)
open C13SmallCliqueEarGeometry (slots witnessed)
open C13CliqueNineShortBudget (cliqueSet in_clique)
open C13CliqueTenRowLedger (row by_image directed_rows)
open C13PartitionEdgeLedger (directed symmetric)
open C13SixThirtyFastArithmetic (fastCap fastCap_exact)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "earOld%" module:ident name:ident : term => 
  pure (Lean.mkIdent (Lean.mkPrivateNameCore module.getId name.getId))

variable {n : Nat} {a : Fin 3} {G : Graph n} {f : Fin (clique a) ↪ Fin n}

private theorem geometry (a : Fin 3) : 7 ≤ threshold a ∧ threshold a ≤ 9 ∧ 3 ≤ clique a := by
  have := a.isLt
  unfold threshold base clique
  omega

private theorem slot_limit (M : Shortest G f (threshold a)) (long : 2*threshold a ≤ M.length)
    {z : Fin n} (out : z∉Set.range f) (fresh : z∉Set.range M.route.path.vertex) :
    (slots M z).card ≤ 6 := by
  classical
  let S := slots M z
  by_cases empty : S=∅
  · change S.card ≤ 6
    simp [empty]
  let u := S.min' (Finset.nonempty_iff_ne_empty.mpr empty)
  have hu : u∈S := Finset.min'_mem _ _
  let A := S.filter (fun q=> q ≤ u+2)
  let B := S.filter (fun q=> u+2 < q)
  have bound (q : Nat) (hq : q∈S) : u ≤ q ∧ q ≤ M.length := by
    obtain ⟨i,hi,_⟩ := (witnessed M z q).mp hq
    exact ⟨Finset.min'_le _ _ hq,hi ▸ Nat.le_of_lt_succ i.isLt⟩
  have far (q : Nat) (hq : q∈B) : u+(M.length+3-threshold a) ≤ q := by
    obtain ⟨member,above⟩ := Finset.mem_filter.mp hq
    have sep := C13SmallCliqueEarGeometry.separated M out fresh hu member (by omega : u+3 ≤ q)
    omega
  have cardA : A.card ≤ 3 := by
    have fit : A⊆Finset.Icc u (u+2) := by
      intro q hq
      obtain ⟨mem,upper⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_Icc.mpr ⟨(bound q mem).1,upper⟩
    have count := Finset.card_le_card fit
    rw [Nat.card_Icc] at count
    omega
  have cardB : B.card ≤ 3 := by
    by_cases emptyB : B=∅
    · simp [emptyB]
    let v := B.min' (Finset.nonempty_iff_ne_empty.mpr emptyB)
    have hv : v∈B := Finset.min'_mem _ _
    have vFar := far v hv
    have fit : B⊆Finset.Icc v (v+2) := by
      intro q hq
      refine Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hq,?_⟩
      by_contra! gap
      have qTop := (bound q (Finset.mem_filter.mp hq).1).2
      have sep := C13SmallCliqueEarGeometry.separated M out fresh (Finset.mem_filter.mp hv).1
        (Finset.mem_filter.mp hq).1 (show v+3 ≤ q by omega)
      omega
    have count := Finset.card_le_card fit
    rw [Nat.card_Icc] at count
    omega
  have cover : S=A∪B := by
    ext q
    simp only [A,B,Finset.mem_union,Finset.mem_filter]
    by_cases present : q∈S <;> simp [present,le_or_gt]
  change S.card ≤ 6
  rw [cover]
  exact (Finset.card_union_le _ _).trans (by omega)

private theorem initial_label (M : Shortest G f (threshold a)) {i : Fin (M.length+1)}
    (left : threshold a ≤ i.val) (inside : i.val < M.length) {c : Fin (clique a)}
    (touch : c∈attachments G f (M.route.path.vertex i)) : c=M.route.a := by
  by_contra different
  let P := M.route.path
  let Q := segment P 0 i (Nat.zero_le _)
  let actual : (relation G).SimplePath i.val M.route.x (P.vertex i) := Q.path.reframe P.first rfl
  have clean (j : Fin (i.val+1)) : actual.vertex j∉Set.range f := by
    have eq : actual.vertex j=Q.path.vertex j := rfl
    obtain ⟨k,_,_,vertex⟩ := Q.contained j
    exact (vertex.trans eq.symm) ▸ M.route.exterior k
  have lower := M.minimal _ left
    ⟨M.route.x,P.vertex i,M.route.a,c,Ne.symm different,M.route.first,attached touch,actual,clean⟩
  omega

private theorem final_label (M : Shortest G f (threshold a)) {i : Fin (M.length+1)}
    (right : threshold a ≤ M.length-i.val) (inside : 0 < i.val) {c : Fin (clique a)}
    (touch : c∈attachments G f (M.route.path.vertex i)) : c=M.route.b := by
  by_contra different
  let P := M.route.path
  let Q := segment P i (Fin.last M.length) (Nat.le_of_lt_succ i.isLt)
  let actual : (relation G).SimplePath (M.length-i.val) (P.vertex i) M.route.y := Q.path.reframe rfl P.last
  have clean (j : Fin (M.length-i.val+1)) : actual.vertex j∉Set.range f := by
    have eq : actual.vertex j=Q.path.vertex j := rfl
    obtain ⟨k,_,_,vertex⟩ := Q.contained j
    exact (vertex.trans eq.symm) ▸ M.route.exterior k
  have lower := M.minimal _ right
    ⟨P.vertex i,M.route.y,c,M.route.b,different,attached touch,M.route.last,actual,clean⟩
  omega

private def eligible (p : Nat) (a : Fin 3) (ij : Fin (p+1)×Fin (p+1)) : Bool :=
  decide (ij.1.val+1=ij.2.val ∨ ij.1.val+(p-ij.2.val) ≤ threshold a-2)

private theorem chord_table : ∀ a : Fin 3,∀ p : Fin 47,2*threshold a ≤ p.val →
    ((RamseyC9.edgePairs (p.val+1)).filter (eligible p.val a)).length ≤ 
      p.val+(threshold a-1)*threshold a/2 := by decide +kernel

private theorem ledger_table : ∀ a : Fin 3,∀ n : Fin 50,38 ≤ n.val→∀ p : Fin 47,
    23 ≤ p.val→2*threshold a ≤ p.val→clique a+p.val+1 ≤ n.val→
    let q := n.val-clique a-(p.val+1)
    (RamseyC9.edgePairs (clique a)).length+p.val+(threshold a-1)*threshold a/2+
      (2*threshold a+2*clique a)+(6+(clique a-1))*q+fastCap q < 
        C13OddRimBudget.manuscriptFloor n.val := by decide +kernel

theorem paid (M : Shortest G f (threshold a)) (lo : 38 ≤ n) (hi : n ≤ 49)
    (dense : C13OddRimBudget.manuscriptFloor n ≤ G.edgeCount)
    (avoid : ¬G.ContainsCycle 13) (complete : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (maximal : ¬∃ q : Fin (clique a+1) ↪ Fin n,∀ i j,i≠j→G.adj (q i) (q j)=true) :
    M.length ≤ 22 := by
  classical
  by_contra! excessive
  have ⟨_,tTop,kLow⟩ := geometry a
  let p := M.length
  have long : 2*threshold a ≤ p := by omega
  let V : Fin (p+1) ↪ Fin n := ⟨M.route.path.vertex,M.route.path.injective⟩
  let P := Finset.univ.map V
  let K := cliqueSet f
  let Q := (K∪P)ᶜ
  have kSize : K.card=clique a := by simp [K,cliqueSet]
  have pSize : P.card=p+1 := by simp [P]
  have out {x : Fin n} (hx : x∈Q) : x∉Set.range f := by
    exact fun eq=> (Finset.mem_compl.mp hx) (Finset.mem_union_left _ ((in_clique f x).mpr eq))
  have fresh {x : Fin n} (hx : x∈Q) : x∉Set.range M.route.path.vertex := by
    rintro ⟨i,rfl⟩
    exact (Finset.mem_compl.mp hx) (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  have apart : Disjoint K P := Finset.disjoint_left.mpr (by
    intro x hk hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hp
    exact M.route.exterior i ((in_clique f _).mp hk))
  have united : (K∪P).card=clique a+p+1 := by rw [Finset.card_union_of_disjoint apart,kSize,pSize];omega
  have fit : clique a+p+1 ≤ n := by simpa [united] using Finset.card_le_univ (K∪P)
  have qSize : Q.card=n-clique a-(p+1) := by
    change ((K∪P)ᶜ).card=_
    rw [Finset.card_compl,Fintype.card_fin,united]
    omega
  have kEdges : G.edgeCountIn K.toList ≤ (RamseyC9.edgePairs (clique a)).length := by
    have perm : ((List.finRange (clique a)).map f).Perm K.toList := by
      apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map f.injective) K.nodup_toList).mpr
      simp [K,cliqueSet]
    have same := G.edgeCountIn_induced f f.injective (List.finRange (clique a))
    rw [Graph.edgeCountIn_finRange,G.edgeCountIn_perm perm] at same
    rw [←same]
    exact List.length_filter_le _ _
  have pEdges : G.edgeCountIn P.toList ≤ p+(threshold a-1)*threshold a/2 := by
    let F := G.induced V V.injective
    have perm : ((List.finRange (p+1)).map V).Perm P.toList := by
      apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map V.injective) P.nodup_toList).mpr
      simp [P]
    have same := G.edgeCountIn_induced V V.injective (List.finRange (p+1))
    rw [Graph.edgeCountIn_finRange,G.edgeCountIn_perm perm] at same
    rw [←same]
    change ((RamseyC9.edgePairs (p+1)).filter (fun ij=> F.adj ij.1 ij.2)).length ≤ _
    have within := (earOld% C13SixDensePathShortcuts Erdos556External.C13SixDensePathShortcuts.filter_le)
      (RamseyC9.edgePairs (p+1)) (fun ij=> F.adj ij.1 ij.2) (eligible p a) (fun ij mem edge=> by
        have order := RamseyC9.edgePairs_lt_of_mem mem
        change ij.1.val < ij.2.val at order
        apply decide_eq_true
        by_cases near : ij.1.val+1=ij.2.val
        · exact Or.inl near
        exact Or.inr (C13SmallCliqueEarGeometry.chord M (i:=ij.1) (j:=ij.2) (by omega) edge))
    exact within.trans (chord_table a ⟨p,by omega⟩ long)
  have qEdges : G.edgeCountIn Q.toList ≤ fastCap Q.card := by
    have old := C13CliqueSixRemainder.paid G Q (by omega) avoid
    have named := fastCap_exact ⟨Q.card,by omega⟩
    change C13CliqueSixRemainder.cap Q.card=fastCap Q.card at named
    exact old.trans_eq named
  have kRow (x : Fin n) (outside : x∉Set.range f) : (row G K x).card ≤ clique a-1 := by
    have same : (row G K x).card=(attachments G f x).card := by
      change (row G (Finset.univ.map f) x).card=_
      rw [by_image]
      rfl
    rw [same]
    exact (earOld% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
      G f complete maximal outside
  have kCut : directed G Q K ≤ (clique a-1)*Q.card := by
    rw [directed_rows]
    have sum := Finset.sum_le_sum (s:=Q) (fun x mem=> kRow x (out mem))
    rwa [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at sum
  have pCut : directed G Q P ≤ 6*Q.card := by
    rw [directed_rows]
    have sum := Finset.sum_le_sum (s:=Q) (fun x mem=> show (row G P x).card ≤ 6 from by
      rw [show (row G P x).card=(slots M x).card from by
        unfold slots
        rw [Finset.card_image_of_injective _ Fin.val_injective]
        exact by_image G (Finset.univ : Finset (Fin (p+1))) V x]
      exact slot_limit M long (out mem) (fresh mem))
    rwa [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at sum
  have kpCut : directed G P K ≤ 2*threshold a+2*clique a := by
    rw [directed_rows,show P=Finset.univ.map V from rfl,Finset.sum_map]
    let I (i : Fin (p+1)) : Prop := i.val=0 ∨ i.val=p
    let J (i : Fin (p+1)) : Prop := i.val < threshold a ∨ p-i.val < threshold a
    let endPts := Finset.univ.filter I
    let near := Finset.univ.filter J
    have row (i : Fin (p+1)) : (row G K (V i)).card ≤ (if I i then clique a else 0)+(if J i then 1 else 0) := by
      have iTop := i.isLt
      by_cases ends : I i
      · have upper := kRow (V i) (M.route.exterior i)
        simp only [ends,ite_true]
        omega
      simp only [ends,ite_false,Nat.zero_add]
      have inside : 0 < i.val ∧ i.val < p := by unfold I at ends;omega
      have same : (row G K (V i)).card=(attachments G f (V i)).card := by
        change (row G (Finset.univ.map f) (V i)).card=_
        rw [by_image]
        rfl
      rw [same]
      by_cases nearI : J i
      · simp only [nearI,ite_true]
        by_cases left : threshold a ≤ i.val
        · exact (Finset.card_le_card (show attachments G f (V i)⊆{M.route.a} from
            fun c hc=> Finset.mem_singleton.mpr (initial_label M left inside.2 hc))).trans (by simp)
        have right : threshold a ≤ p-i.val := by omega
        exact (Finset.card_le_card (show attachments G f (V i)⊆{M.route.b} from
          fun c hc=> Finset.mem_singleton.mpr (final_label M right inside.1 hc))).trans (by simp)
      simp only [nearI,ite_false]
      unfold J at nearI
      exact le_of_eq (C13CliqueRestrictedEar.no_attachment M i (by omega) (by omega) inside)
    have capEnds : endPts.card ≤ 2 := by
      have sub : endPts⊆({0,Fin.last p} : Finset (Fin (p+1))) := by
        intro i mem
        rcases (Finset.mem_filter.mp mem).2 with first|last
        · exact Finset.mem_insert.mpr (Or.inl (Fin.ext first))
        exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext last))
      exact (Finset.card_le_card sub).trans ((Finset.card_insert_le 0 _).trans (by simp))
    have capNear : near.card ≤ 2*threshold a := by
      have mapped : near.image Fin.val ⊆ Finset.Ico 0 (threshold a) ∪ Finset.Icc (p+1-threshold a) p := by
        intro x mem
        obtain ⟨i,within,rfl⟩ := Finset.mem_image.mp mem
        have iTop := i.isLt
        rcases (Finset.mem_filter.mp within).2 with early|late
        · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨Nat.zero_le _,early⟩)
        exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
      have count := (Finset.card_le_card mapped).trans (Finset.card_union_le _ _)
      rw [Finset.card_image_of_injective _ Fin.val_injective,Nat.card_Ico,Nat.card_Icc] at count
      omega
    have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _=> row i)
    rw [Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter,Finset.sum_const,Finset.sum_const,
      Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,Nat.mul_one] at sum
    change _ ≤ endPts.card*clique a+near.card at sum
    have endBudget := Nat.mul_le_mul_right (clique a) capEnds
    omega
  have cover : K∪P∪Q=Finset.univ := Finset.union_compl _
  have apartQ : Disjoint (K∪P) Q := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_compl.mp y) x)
  have split := (liveEdgeSplit%) G (K∪P) Q apartQ
  have first := (liveEdgeSplit%) G K P apart
  have total : G.edgeCountIn (Finset.univ : Finset (Fin n)).toList=G.edgeCount := by
    rw [←Graph.edgeCountIn_finRange]
    exact G.edgeCountIn_perm ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr (by simp))
  rw [cover,total,first,symmetric G K P,symmetric G (K∪P) Q] at split
  have cutParts : directed G Q (K∪P)=directed G Q K+directed G Q P := by
    simp only [symmetric G Q, directed_rows,Finset.sum_union apart]
  rw [cutParts] at split
  have number := ledger_table a ⟨n,by omega⟩ lo ⟨p,by omega⟩ excessive long fit
  change (RamseyC9.edgePairs (clique a)).length+p+(threshold a-1)*threshold a/2+
    (2*threshold a+2*clique a)+(6+(clique a-1))*(n-clique a-(p+1))+fastCap (n-clique a-(p+1)) < 
      C13OddRimBudget.manuscriptFloor n at number
  rw [←qSize,Nat.add_mul] at number
  omega

#print axioms paid
end Erdos556External.C13SmallCliqueLongEarCap
