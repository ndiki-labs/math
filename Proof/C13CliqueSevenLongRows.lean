module
import all C13CliqueSevenChordBudget
import all C13CliqueTenRowLedger

/-! Christian Hissibini, private. Count the actual edges on the
shortest long return, using its consecutive edges and the retained chords. -/
namespace Erdos556External.C13CliqueSevenLongRows

open RamseyC12 C13CliqueRestrictedEar C13CliqueSevenChordBudget
open C13CliqueTenRowLedger
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

variable {n : Nat} {G : Graph n} {f : Fin 7 ↪ Fin n}

def labels (M : Shortest G f 5) : Fin (M.length+1) ↪ Fin n :=
  ⟨M.route.path.vertex,M.route.path.injective⟩

noncomputable def pathSet (M : Shortest G f 5) : Finset (Fin n) := Finset.univ.map (labels M)

theorem in_path (M : Shortest G f 5) (x : Fin n) :
    x∈pathSet M ↔ x∈Set.range M.route.path.vertex := by simp [pathSet,labels,Set.mem_range]

theorem path_edges (M : Shortest G f 5) (long : 11≤M.length) :
    G.edgeCountIn (pathSet M).toList≤M.length+8 := by
  classical
  let p := M.length
  let V := labels M
  let P := pathSet M
  let pairs : Finset (Fin (p+1) × Fin (p+1)) := Finset.univ
  let adj (d : Fin (p+1) × Fin (p+1)) := G.adj (V d.1) (V d.2)=true
  let up := pairs.filter (fun d=>d.1.val < d.2.val ∧ adj d)
  let down := pairs.filter (fun d=>d.2.val < d.1.val ∧ adj d)
  let E := pairs.filter adj
  have antisym : Disjoint up down := Finset.disjoint_left.mpr (by
    intro x hx hy
    have early := (Finset.mem_filter.mp hx).2.1
    have later := (Finset.mem_filter.mp hy).2.1
    omega)
  have cover : up∪down=E := by
    ext d
    simp only [up,down,E,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (⟨all,_,e⟩|⟨all,_,e⟩)
      · exact ⟨all,e⟩
      exact ⟨all,e⟩
    rintro ⟨all,e⟩
    have different : d.1.val≠d.2.val := by
      intro h
      have eq : d.1=d.2 := Fin.ext h
      change G.adj (V d.1) (V d.2)=true at e
      rw [eq,G.loopless] at e
      cases e
    by_cases increasing : d.1.val < d.2.val
    · exact Or.inl ⟨all,increasing,e⟩
    exact Or.inr ⟨all,by omega,e⟩
  have twin : up.map (Equiv.prodComm (Fin (p+1)) (Fin (p+1))).toEmbedding=down := by
    ext d
    constructor
    · intro hd
      obtain ⟨⟨i,j⟩,h,rfl⟩ := Finset.mem_map.mp hd
      obtain ⟨_,order,edge⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,order,(G.symm _ _).trans edge⟩
    intro hd
    obtain ⟨_,order,edge⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_map.mpr ⟨(d.2,d.1),Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,order,(G.symm _ _).trans edge⟩,by cases d;rfl⟩
  have cardTwin := congrArg Finset.card twin
  rw [Finset.card_map] at cardTwin
  have cardWhole := Finset.card_union_of_disjoint antisym
  rw [cover,←cardTwin] at cardWhole
  have diagonal := C13PartitionEdgeLedger.diagonal G P
  rw [directed_rows] at diagonal
  change (∑ x∈Finset.univ.map V,(row G P x).card)=_ at diagonal
  rw [Finset.sum_map] at diagonal
  have rowPair (i : Fin (p+1)) : (row G P (V i)).card=
      ∑ j : Fin (p+1),if adj (i,j) then 1 else 0 := by
    change (row G (Finset.univ.map V) (V i)).card=_
    rw [by_image,Finset.card_eq_sum_ones,Finset.sum_filter]
  simp_rw [rowPair] at diagonal
  have paired : E.card=∑ i : Fin (p+1),∑ j : Fin (p+1),if adj (i,j) then 1 else 0 := by
    unfold E
    rw [Finset.card_eq_sum_ones,Finset.sum_filter]
    change (∑ x∈pairs,if adj x then 1 else 0)=_
    rw [show pairs=(Finset.univ : Finset (Fin (p+1)))×ˢFinset.univ by simp [pairs],
      Finset.sum_product]
  let consecutive : Fin p ↪ Fin (p+1) × Fin (p+1) :=
    ⟨fun i=>(i.castSucc,i.succ),fun _ _ same=>Fin.castSucc_injective _ (congrArg Prod.fst same)⟩
  let chordMap : Fin 4 × Fin 4 ↪ Fin (p+1) × Fin (p+1) :=
    ⟨fun d=>(left M long d.1,right M d.2),by
      intro a b same
      apply Prod.ext
      · exact Fin.ext (congrArg (fun t=>t.1.val) same)
      apply Fin.ext
      have eq := congrArg (fun t=>t.2.val) same
      have fitA := a.2.isLt
      have fitB := b.2.isLt
      change p-a.2.val=p-b.2.val at eq
      omega⟩
  have including : up⊆(Finset.univ.map consecutive)∪((present M long).map chordMap) := by
    intro d hd
    obtain ⟨_,increasing,edge⟩ := Finset.mem_filter.mp hd
    have rightTop := d.2.isLt
    by_cases near : d.1.val+1=d.2.val
    · apply Finset.mem_union_left
      let i : Fin p := ⟨d.1.val,by omega⟩
      exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,Prod.ext (Fin.ext rfl) (Fin.ext near)⟩
    have space : d.1.val+(p-d.2.val)≤3 := by
      by_contra! tooFar
      exact chord M d.1 d.2 (by omega) (by omega) edge
    let a : Fin 4 := ⟨d.1.val,by omega⟩
    let b : Fin 4 := ⟨p-d.2.val,by omega⟩
    have point : chordMap (a,b)=d := Prod.ext (Fin.ext rfl) (Fin.ext (by
      change p-(p-d.2.val)=d.2.val
      omega))
    apply Finset.mem_union_right
    refine Finset.mem_map.mpr ⟨(a,b),?_,point⟩
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,space⟩
    change adj (chordMap (a,b))
    rwa [point]
  have total := (Finset.card_le_card including).trans (Finset.card_union_le _ _)
  rw [Finset.card_map,Finset.card_map,Finset.card_univ,Fintype.card_fin] at total
  have chords := paid M long
  have doubled : E.card=2*G.edgeCountIn P.toList := paired.trans diagonal
  rw [doubled] at cardWhole
  have sizeEq : G.edgeCountIn P.toList=up.card := by omega
  change G.edgeCountIn P.toList≤p+8
  rw [sizeEq]
  omega

#print axioms path_edges
end Erdos556External.C13CliqueSevenLongRows
