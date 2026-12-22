module
public meta import Lean.PrivateName
import all C5ExteriorIncidentBudget

/-! Separate the exact cut of the real closed neighbourhood from the
two internal edge counts. The exterior degree cap then charges that
same cut, instead of bounding its two occurrences independently. -/
namespace Erdos556External.C5ExteriorDegreeLedger

open RamseyC12 C12ShortCircumference C5NeighbourhoodExterior C5NeighbourhoodEdges
open C5NeighbourhoodReserve C5NeighbourhoodBudget
open scoped BigOperators
set_option autoImplicit false

macro "ledgerPrivate%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C5NeighbourhoodBudget name.getId))

theorem exact_counts {n : Nat} (G : Graph n) (v : Fin n) :
    let B := insert v (near G v)
    let E := exterior G v
    G.edgeCount = G.degree v + G.edgeCountIn (active G v).toList +
      G.edgeCountIn E.toList + G.cutCount E.toList B.toList := by
  classical
  intro B E
  let H := relation G
  let N := near G v
  let I := isolates G v
  let A := active G v
  let C : Finset (Fin n) := {v}
  have out : v∉N := fun h=>H.loopless v (Finset.mem_filter.mp h).2
  have sepCN : Disjoint C N := Finset.disjoint_left.mpr (by simpa [C] using out)
  have star : G.cutCount C.toList N.toList=G.degree v := by
    rw [show C.toList=[v] from by simp [C]]
    change G.degreeIn N.toList v+0=G.degree v
    rw [Nat.add_zero,degree_card]
    have all : N.filter (fun x=>G.adj v x=true)=N := by ext x; simp [N,near]
    rw [all]
    exact C12AnchorCutBudget.whole G v
  have one : G.edgeCountIn C.toList=0 := by simp [C,Graph.edgeCountIn,Graph.degreeIn]
  have iIn : I⊆N := Finset.filter_subset _ _
  obtain ⟨cover, apart, _⟩ :=
    (ledgerPrivate% Erdos556External.C5NeighbourhoodBudget.partition) N I iIn
  change I∪A=N at cover
  change Disjoint I A at apart
  have zeroI : G.edgeCountIn I.toList=0 :=
    no_edges G _ (fun x hx y hy=>
      (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2 y (iIn (Finset.mem_toList.mp hy)))
  have zeroA : G.cutCount I.toList A.toList=0 :=
    G.cutCount_zero _ _ (fun x hx y hy=>
      (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2 y (Finset.mem_sdiff.mp (Finset.mem_toList.mp hy)).1)
  have nearCount := edge_split G I A apart
  rw [cover,zeroI,zeroA,Nat.zero_add,Nat.add_zero] at nearCount
  have coreCount := edge_split G C N sepCN
  have unionCore : C∪N=B := by simp [C,B,N]
  rw [unionCore,one,star,nearCount,Nat.zero_add,Nat.add_comm] at coreCount
  obtain ⟨coverE,sepBE,_⟩ :=
    (ledgerPrivate% Erdos556External.C5NeighbourhoodBudget.partition)
      (Finset.univ : Finset (Fin n)) B (Finset.subset_univ _)
  change B∪E=Finset.univ at coverE
  change Disjoint B E at sepBE
  have total := edge_split G E B sepBE.symm
  have order : (Finset.univ : Finset (Fin n)).toList.Perm (List.finRange n) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr
    intro x
    simp
  have countWhole := (G.edgeCountIn_perm order).trans (G.edgeCountIn_finRange)
  rw [Finset.union_comm E B,coverE,countWhole,coreCount] at total
  change G.edgeCount = G.degree v + G.edgeCountIn A.toList +
    G.edgeCountIn E.toList + G.cutCount E.toList B.toList
  omega

theorem cut_cap {n : Nat} (G : Graph n) (v : Fin n) (avoid : ¬ G.ContainsCycle 5) :
    let B := insert v (near G v)
    G.cutCount (exterior G v).toList B.toList ≤
      (singleRows G v).card+2*(twice G v).card+
        (isolates G v).card*(largeRows G v).card := by
  classical
  intro B
  let H := relation G
  let N := near G v
  let I := isolates G v
  let E := exterior G v
  let M := multiple G v
  let T := largeRows G v
  let Q := twice G v
  let R := lowerRows G v
  let Z := zeroRows G v
  let L := singleRows G v
  change G.cutCount E.toList B.toList ≤ L.card+2*Q.card+I.card*T.card
  have shape : E=(Finset.univ.erase v) \ N := by
    ext x
    simp [E,exterior,N,Finset.mem_sdiff,Finset.mem_erase,not_or]
  have tSpec (x : Fin n) : x∈T ↔ x∈E ∧ 3≤(row G v x).card := by
    unfold T largeRows
    rw [←shape]
    exact Finset.mem_filter
  have tIn : T⊆M := fun x hx=>Finset.mem_filter.mpr
    ⟨((tSpec x).mp hx).1,by have := ((tSpec x).mp hx).2; omega⟩
  obtain ⟨uQT,sQT,_⟩ := (ledgerPrivate% Erdos556External.C5NeighbourhoodBudget.partition) M T tIn
  change T∪Q=M at uQT
  change Disjoint T Q at sQT
  obtain ⟨uMR,sMR,_⟩ := (ledgerPrivate% Erdos556External.C5NeighbourhoodBudget.partition)
    E M (Finset.filter_subset _ _)
  change M∪R=E at uMR
  change Disjoint M R at sMR
  obtain ⟨uZL,sZL,_⟩ := (ledgerPrivate% Erdos556External.C5NeighbourhoodBudget.partition)
    R Z (Finset.filter_subset _ _)
  change Z∪L=R at uZL
  change Disjoint Z L at sZL
  have notNear (x : Fin n) (hx : x∈E) : v≠x ∧ ¬H.Adj v x := by
    have free := (Finset.mem_sdiff.mp hx).2
    exact ⟨fun eq=>free (eq ▸ Finset.mem_insert_self _ _),
      fun link=>free (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, link⟩))⟩
  have noT (x : Fin n) (hx : x∈T) : row G v x⊆I := by
    obtain ⟨outer,wide⟩ := (tSpec x).mp hx
    obtain ⟨notCentre,far⟩ := notNear x outer
    intro a ha
    have aIn : a∈N := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2.1⟩
    refine Finset.mem_filter.mpr ⟨aIn,?_⟩
    intro y hy
    exact Bool.eq_false_of_not_eq_true
      (isolate_neighbours G v avoid far notCentre wide ha y (Finset.mem_filter.mp hy).2)
  have attachment (x : Fin n) (hx : x∈E) : B.filter (fun y=>G.adj x y=true)=row G v x := by
    have noV : G.adj x v≠true := fun link=>(notNear x hx).2 (H.symmetric link)
    ext y
    by_cases atV : y=v
    · subst y
      simp [B,row,noV]
    simp [B,near,row,atV]
  have cutE : G.cutCount E.toList B.toList=∑ x∈E,(row G v x).card := by
    rw [(ledgerPrivate% Erdos556External.C5NeighbourhoodBudget.across)]
    exact Finset.sum_congr rfl (fun x hx=>congrArg Finset.card (attachment x hx))
  have lBill : (∑ x∈L,(row G v x).card)≤L.card := by
    simpa using Finset.sum_le_sum (s:=L) (fun x hx=>(C5ExteriorSingles.single_size G v x hx).le)
  have zBill : (∑ x∈Z,(row G v x).card)=0 :=
    Finset.sum_eq_zero (fun _ hx=>(Finset.mem_filter.mp hx).2)
  have qBill : (∑ x∈Q,(row G v x).card)≤2*Q.card := by
    have term (x : Fin n) (hx : x∈Q) : (row G v x).card≤2 := by
      obtain ⟨inM,notT⟩ := Finset.mem_sdiff.mp hx
      by_contra! many
      exact notT ((tSpec x).mpr ⟨(Finset.mem_filter.mp inM).1,by omega⟩)
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s:=Q) term
  have tBill : (∑ x∈T,(row G v x).card)≤I.card*T.card := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s:=T)
      (fun x hx=>Finset.card_le_card (noT x hx))
  rw [cutE,←uMR,Finset.sum_union sMR,←uQT,Finset.sum_union sQT,
    ←uZL,Finset.sum_union sZL,zBill,Nat.zero_add]
  omega

#print axioms exact_counts
#print axioms cut_cap
end Erdos556External.C5ExteriorDegreeLedger
