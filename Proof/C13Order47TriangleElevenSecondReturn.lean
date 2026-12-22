module
import all C13SmallCliqueLongEarCap
import all C13Order47TriangleElevenLarge
import all C13SmallCliqueBudget

/-! The second long return cannot fit inside the actual exterior of
order 32 with at least 231 edges. -/
namespace Erdos556External.C13Order47TriangleElevenSecondReturn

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

variable {n : Nat} {a : Fin 3} {G : Graph n} {f : Fin (clique a) ↪ Fin n}

private abbrev geometry := (earOld% C13SmallCliqueLongEarCap Erdos556External.C13SmallCliqueLongEarCap.geometry)
private abbrev eligible := (earOld% C13SmallCliqueLongEarCap Erdos556External.C13SmallCliqueLongEarCap.eligible)
private abbrev chord_table := (earOld% C13SmallCliqueLongEarCap Erdos556External.C13SmallCliqueLongEarCap.chord_table)

private theorem ledger_table : ∀ a : Fin 3,∀ p : Fin 47,
    23 ≤ p.val→2*threshold a ≤ p.val→clique a+p.val+1 ≤ 32→
    let q := 32-clique a-(p.val+1)
    (RamseyC9.edgePairs (clique a)).length+p.val+(threshold a-1)*threshold a/2+
      (2*threshold a+2*clique a)+(6+(clique a-1))*q+fastCap q < 231 := by decide +kernel

private theorem brief (M : Shortest G f (threshold a)) (size : n=32)
    (dense : 231≤G.edgeCount)
    (avoid : ¬G.ContainsCycle 13) (complete : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (maximal : ¬∃ q : Fin (clique a+1) ↪ Fin n,∀ i j,i≠j→G.adj (q i) (q j)=true) :
    M.length ≤ 22 := by
  classical
  subst n
  by_contra! excessive
  have ⟨_,tTop,kLow⟩ := geometry a
  let p := M.length
  have long : 2*threshold a ≤ p := by omega
  let V : Fin (p+1) ↪ Fin 32 := ⟨M.route.path.vertex,M.route.path.injective⟩
  let P := Finset.univ.map V
  let K := cliqueSet f
  let Q := (K∪P)ᶜ
  have kSize : K.card=clique a := by simp [K,cliqueSet]
  have pSize : P.card=p+1 := by simp [P]
  have out {x : Fin 32} (hx : x∈Q) : x∉Set.range f := by
    exact fun eq=> (Finset.mem_compl.mp hx) (Finset.mem_union_left _ ((in_clique f x).mpr eq))
  have fresh {x : Fin 32} (hx : x∈Q) : x∉Set.range M.route.path.vertex := by
    rintro ⟨i,rfl⟩
    exact (Finset.mem_compl.mp hx) (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  have apart : Disjoint K P := Finset.disjoint_left.mpr (by
    intro x hk hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hp
    exact M.route.exterior i ((in_clique f _).mp hk))
  have united : (K∪P).card=clique a+p+1 := by rw [Finset.card_union_of_disjoint apart,kSize,pSize];omega
  have fit : clique a+p+1 ≤ 32 := by simpa [united] using Finset.card_le_univ (K∪P)
  have qSize : Q.card=32-clique a-(p+1) := by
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
  have kRow (x : Fin 32) (outside : x∉Set.range f) : (row G K x).card ≤ clique a-1 := by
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
      exact (earOld% C13SmallCliqueLongEarCap Erdos556External.C13SmallCliqueLongEarCap.slot_limit) M long (out mem) (fresh mem))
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
            fun c hc=> Finset.mem_singleton.mpr ((earOld% C13SmallCliqueLongEarCap Erdos556External.C13SmallCliqueLongEarCap.initial_label) M left inside.2 hc))).trans (by simp)
        have right : threshold a ≤ p-i.val := by omega
        exact (Finset.card_le_card (show attachments G f (V i)⊆{M.route.b} from
          fun c hc=> Finset.mem_singleton.mpr ((earOld% C13SmallCliqueLongEarCap Erdos556External.C13SmallCliqueLongEarCap.final_label) M right inside.1 hc))).trans (by simp)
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
  have total : G.edgeCountIn (Finset.univ : Finset (Fin 32)).toList=G.edgeCount := by
    rw [←Graph.edgeCountIn_finRange]
    exact G.edgeCountIn_perm ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr (by simp))
  rw [cover,total,first,symmetric G K P,symmetric G (K∪P) Q] at split
  have cutParts : directed G Q (K∪P)=directed G Q K+directed G Q P := by
    simp only [symmetric G Q, directed_rows,Finset.sum_union apart]
  rw [cutParts] at split
  have number := ledger_table a ⟨p,by omega⟩ excessive long fit
  change (RamseyC9.edgePairs (clique a)).length+p+(threshold a-1)*threshold a/2+
    (2*threshold a+2*clique a)+(6+(clique a-1))*(32-clique a-(p+1))+fastCap (32-clique a-(p+1)) < 
      231 at number
  rw [←qSize,Nat.add_mul] at number
  omega


private theorem moderateTable : ∀ q : Fin 12,1≤q.val →
    C13SmallCliqueDenseRows.fixed 0 q+C13SmallCliqueExteriorCaps.cap (17-q.val)+6*(17-q.val)<231 := by
  decide +kernel

theorem excludes (T : C13ColourSmallCliqueReturns.Triangular G) (tri : T.a=0)
    (size : n=32) (dense : 231≤G.edgeCount) (avoid : ¬G.ContainsCycle 13) : False := by
  classical
  let W := C13SmallCliquePhysicalCut.exterior T
  have short := brief T.route size dense avoid T.complete T.maximal
  obtain ⟨D⟩ := C13SmallCliqueCoreDebits.paid T short avoid
  let q : Fin 12 := ⟨T.route.length-11,by have := T.long;omega⟩
  have eq : q.val+11=T.route.length := by have := T.long;dsimp [q];omega
  obtain ⟨balance,markDebit,_,_,_,_,budget⟩ := C13SmallCliqueBudget.paid T D q eq (by omega) avoid
  let H := C13SmallCliquePhysicalCut.marked T
  let L := C13SmallCliquePhysicalCut.light T
  have mSub : H⊆W := Finset.filter_subset _ _
  have sum : W.card=H.card+L.card := by
    have mCount := Finset.card_le_card mSub
    have lightCount := Finset.card_sdiff_of_subset mSub
    change L.card=W.card-H.card at lightCount
    omega
  have cage : clique T.a=3 := by rw [tri];decide
  change clique T.a+T.route.length+1+H.card+L.card=n at balance
  have width : W.card=17-q.val := by omega
  let parts := D.cut.parts
  let right := D.cut.core.right.card
  change C13SmallCliquePhysicalCut.degree T.a*parts≤H.card at markDebit
  have degree : C13SmallCliquePhysicalCut.degree T.a=5 := by rw [tri];decide
  rw [degree] at markDebit
  change G.edgeCount≤C13SmallCliqueBudget.scoreWith T.a q H.card L.card parts right
    (G.edgeCountIn W.toList) at budget
  have projected := congrArg (fun a=>C13SmallCliqueBudget.scoreWith a q H.card L.card parts right
    (G.edgeCountIn W.toList)) tri
  rw [projected] at budget
  have floor : G.edgeCount≤C13SmallCliqueDenseRows.fixed 0 q+
      G.edgeCountIn W.toList+6*W.card := by
    have smallMarked : C13SmallCliqueBudget.markedFee 0 H.card parts≤6*H.card := by
      unfold C13SmallCliqueBudget.markedFee
      change 6*(H.card-5*parts)+2*(5*parts)≤6*H.card
      omega
    have smallLight : C13SmallCliqueBudget.lightFee 0 L.card right≤6*L.card := by
      simp [C13SmallCliqueBudget.lightFee]
    change G.edgeCount≤C13SmallCliqueDenseRows.fixed 0 q+G.edgeCountIn W.toList+
      C13SmallCliqueBudget.markedFee 0 H.card parts+
      C13SmallCliqueBudget.lightFee 0 L.card right at budget
    omega
  have bound := C13SmallCliqueExteriorCaps.paid G W (by omega) avoid
  by_cases bigger : 1≤q.val
  · have numeric := moderateTable q bigger
    rw [←width] at numeric
    omega
  have qZero : q.val=0 := by omega
  have eleven : T.route.length=11 := by omega
  have wSize : W.card=17 := by omega
  have outside : W.Nonempty := Finset.card_pos.mp (by omega)
  have pay := C13Order47TriangleElevenLarge.ledger (T:=T)
    (⟨eleven.symm,by rw [tri];decide⟩ : C13Order43MotifEmbedding.ModeOf T 0)
  let v : C13Order43MotifEmbedding.ModeOf T 0 := ⟨eleven.symm,by rw [tri];decide⟩
  have core : G.edgeCountIn (C13SmallCliqueChordCap.pathSet T∪cliqueSet T.vertices).toList≤41 := by
    rcases C13Order47TriangleElevenCoreCheck.actualCap tri eleven avoid outside with few|⟨_,_,lim⟩
    · exact few.trans (by decide)
    exact lim
  have fees := Finset.sum_le_sum (s:=W) (fun z hz=>(show (C13Order43MotifPaid.support v z).length≤6 from C13Order43MotifPaid.row_le v hz avoid))
  rw [Finset.sum_const,Nat.nsmul_eq_mul,wSize] at fees
  change G.edgeCount=G.edgeCountIn (C13SmallCliqueChordCap.pathSet T∪cliqueSet T.vertices).toList+
    G.edgeCountIn W.toList+(∑ z∈W,(C13Order43MotifPaid.support v z).length) at pay
  rw [wSize,show C13SmallCliqueExteriorCaps.cap 17=81 by decide +kernel] at bound
  clear * - core dense fees pay bound
  omega

#print axioms excludes
end Erdos556External.C13Order47TriangleElevenSecondReturn
