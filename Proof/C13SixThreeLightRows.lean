module
import all C13SixLightPairDebit

/-! Christian Hissibini, private. With at most three light
vertices, a large overlap isolates the third row of the cut. -/
namespace Erdos556External.C13SixThreeLightRows

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueSixLongBudget C13CliqueTenRowLedger C13CliqueSevenBipartiteCore C13SixLightPairDebit
open C13PartitionEdgeLedger (directed symmetric)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

variable {n : Nat} {G : Graph n} {H L : Finset (Fin n)}

private theorem forbid_link (apart : Disjoint H L) (free : Free G H L) {u v w : Fin n}
    (uL : u∈L) (vL : v∈L) (wL : w∈L) (uv : u≠v) (uw : u≠w) (vw : v≠w)
    (many : 4≤(common G H u v).card) (large : 2≤(row G H w).card) :
    Disjoint (row G H v) (row G H w) := by
  classical
  apply Finset.disjoint_left.mpr
  intro c cv cw
  obtain ⟨d,hd,dc'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({c}:Finset (Fin n)).card<(row G H w).card by simp;omega)
  have dc : d≠c := by simpa using dc'
  obtain ⟨a,ha,af⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({c,d}:Finset (Fin n)).card<(common G H u v).card by simp [dc.symm];omega)
  obtain ⟨b,hb,bf⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a,c,d}:Finset (Fin n)).card<(common G H u v).card by
      have small : ({a,c,d}:Finset (Fin n)).card≤3 := by
        have fit := Finset.card_insert_le a ({c,d}:Finset (Fin n))
        simp [dc.symm] at fit
        omega
      omega)
  obtain ⟨aH,ua⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp ha).1
  obtain ⟨bH,ub⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hb).1
  obtain ⟨cH,vc⟩ := Finset.mem_filter.mp cv
  obtain ⟨dH,wd⟩ := Finset.mem_filter.mp hd
  have vb := (Finset.mem_filter.mp (Finset.mem_inter.mp hb).2).2
  have wc := (Finset.mem_filter.mp cw).2
  have diff {a b : Fin n} (aH : a∈H) (bL : b∈L) : a≠b :=
    fun h=>Finset.disjoint_left.mp apart aH (h.symm ▸ bL)
  have af' : a≠c ∧ a≠d := by simpa using af
  have bf' : b≠a ∧ b≠c ∧ b≠d := by simpa using bf
  have nodup : [a,u,b,v,c,w,d].Nodup := by
    simp [bf'.1.symm,af'.1,af'.2,uv,uw,vw,bf'.2.1,bf'.2.2,dc.symm,
      diff aH uL,diff aH vL,diff aH wL,(diff bH uL).symm,diff bH vL,diff bH wL,
      (diff cH uL).symm,(diff cH vL).symm,diff cH wL,
      (diff dH uL).symm,(diff dH vL).symm,(diff dH wL).symm]
  have inside (q : Fin n) (mem : q∈[a,u,b,v,c,w,d]) : q∈H∪L := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Finset.mem_union_left _ aH
    · exact Finset.mem_union_right _ uL
    · exact Finset.mem_union_left _ bH
    · exact Finset.mem_union_right _ vL
    · exact Finset.mem_union_left _ cH
    · exact Finset.mem_union_right _ wL
    exact Finset.mem_union_left _ dH
  exact (pairSix%) free a u b v c w d aH dH nodup inside
    ((G.symm _ _).trans ua) ub ((G.symm _ _).trans vb) vc ((G.symm _ _).trans wc) wd

def surcharge (l t : Nat) : Nat := if l=2 then t else if t≤3 then 3*t else t+1

theorem paid (apart : Disjoint H L) (free : Free G H L) (lower : 2≤L.card) (upper : L.card≤3) :
    ∃ u∈L,∃ v∈L,u≠v ∧ directed G H L≤H.card+surcharge L.card (common G H u v).card := by
  classical
  let choices := (L ×ˢ L).filter (fun q=>q.1≠q.2)
  have possible : choices.Nonempty := by
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0<L.card by omega)
    obtain ⟨v,hv,ne⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({u}:Finset (Fin n)).card<L.card by simpa only [Finset.card_singleton] using (show 1<L.card by omega))
    exact ⟨(v,u),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv,hu⟩,by simpa using ne⟩⟩
  obtain ⟨⟨u,v⟩,selected,maximal⟩ := Finset.exists_max_image choices
    (fun q=>(common G H q.1 q.2).card) possible
  obtain ⟨both,uv⟩ := Finset.mem_filter.mp selected
  obtain ⟨uL,vL⟩ := Finset.mem_product.mp both
  have ne : u≠v := uv
  let t := (common G H u v).card
  let A := row G H u
  let B := row G H v
  have union := Finset.card_union_add_card_inter A B
  have unionCap := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    : A∪B⊆H)
  change (A∪B).card+t=A.card+B.card at union
  refine ⟨u,uL,v,vL,ne,?_⟩
  rw [symmetric G H L,directed_rows]
  by_cases two : L.card=2
  · have labels : ({u,v} : Finset (Fin n))=L := Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff,uL,vL]) (by simp [ne,two])
    rw [←labels,Finset.sum_insert (by simp [ne]),Finset.sum_singleton]
    rw [show ({u,v}:Finset (Fin n)).card=L.card from congrArg Finset.card labels]
    change A.card+B.card≤H.card+surcharge L.card t
    simp [surcharge,two]
    omega
  let S : Finset (Fin n) := {u,v}
  have subset : S⊆L := by simp [S,Finset.insert_subset_iff,uL,vL]
  have stock : (L\S).card=1 := by rw [Finset.card_sdiff_of_subset subset];simp [S,ne];omega
  obtain ⟨w,wh⟩ := Finset.card_pos.mp (show 0<(L\S).card by omega)
  obtain ⟨wL,ww⟩ := Finset.mem_sdiff.mp wh
  have diff : w≠u ∧ w≠v := by simpa [S] using ww
  have labels : ({u,v,w} : Finset (Fin n))=L := Finset.eq_of_subset_of_card_le
    (by simp [Finset.insert_subset_iff,uL,vL,wL]) (by rw [show L.card=3 by omega];simp [ne,diff.1.symm,diff.2.symm])
  rw [←labels,Finset.sum_insert (by simp [ne,diff.1.symm]),Finset.sum_insert (by simp [diff.2.symm]),Finset.sum_singleton]
  let C := row G H w
  rw [show ({u,v,w}:Finset (Fin n)).card=L.card from congrArg Finset.card labels]
  change A.card+(B.card+C.card)≤H.card+surcharge L.card t
  by_cases small : t≤3
  · simp only [surcharge,ite_eq_right two,ite_eq_left small]
    have U := Finset.card_union_add_card_inter (A∪B) C
    have union' : (A∪B)∪C⊆H := Finset.union_subset
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
    have uBound := Finset.card_le_card union'
    have intersection : ((A∪B)∩C).card≤(A∩C).card+(B∩C).card := by
      rw [Finset.union_inter_distrib_right]
      exact Finset.card_union_le _ _
    have ac := maximal (u,w) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨uL,wL⟩,diff.1.symm⟩)
    have bc := maximal (v,w) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨vL,wL⟩,diff.2.symm⟩)
    change (A∩C).card≤t at ac
    change (B∩C).card≤t at bc
    omega
  simp only [surcharge,ite_eq_right two,ite_eq_right small]
  by_cases light : C.card≤1
  · omega
  have noneBC := forbid_link apart free uL vL wL ne diff.1.symm diff.2.symm
    (by change 4≤t;omega) (show 2≤C.card by omega)
  have noneAC := forbid_link apart free vL uL wL ne.symm diff.2.symm diff.1.symm
    (by rw [common,Finset.inter_comm];change 4≤t;omega) (show 2≤C.card by omega)
  have sep : Disjoint (A∪B) C := Finset.disjoint_union_left.mpr ⟨noneAC,noneBC⟩
  have combo := Finset.card_union_of_disjoint sep
  have all : (A∪B)∪C⊆H := Finset.union_subset
    (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
  have cap := Finset.card_le_card all
  omega

#print axioms paid
end Erdos556External.C13SixThreeLightRows

