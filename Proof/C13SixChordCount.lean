module
public meta import Lean.PrivateName
import all C13CliqueSixLongRows

/-! Christian Hissibini, private. Classify the physical chord set by
its largest terminal offset. Each small class is covered by groups
whose chords cannot occur together in the same shortest return. -/
namespace Erdos556External.C13SixChordCount

open RamseyC12 C13CliqueRestrictedEar C13CliqueSixLongRows C13CliqueSixChordBudget
open C13CliqueTenRowLedger (row directed_rows)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "sixChordFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueSixChordBudget name.getId))

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

def chordCap (t : Fin 6) : Nat := ![0,1,3,4,6,7] t

private def mask (t : Fin 6) (i : Fin 7) : Finset (Fin 5×Fin 5) :=
  let base : Fin 7→Finset (Fin 5×Fin 5) :=
    if t=5 then ![{(0,0)},{(0,1),(2,0)},{(0,2),(1,0)},{(0,3),(1,1),(3,0)},
      {(0,4),(1,2),(3,1)},{(1,3),(2,1),(4,0)},{(2,2)}]
    else if t=4 then ![{(0,0)},{(0,1),(2,0)},{(0,2),(1,0)},{(0,3),(1,1),(3,0)},
      {(1,2)},{(2,1)},∅]
    else if t=3 then ![{(0,0)},{(0,1),(2,0)},{(0,2),(1,0)},{(1,1)},∅,∅,∅]
    else ![{(0,0)},{(0,1)},{(1,0)},∅,∅,∅,∅]
  if i.val<chordCap t then base i else ∅

private theorem cover : ∀ t : Fin 6,∀ x : Fin 5×Fin 5,x.1.val+x.2.val<t.val →
    ∃ i : Fin 7,x∈mask t i := by decide +kernel

private theorem incompatibility : ∀ t : Fin 6,∀ i : Fin 7,∀ x∈mask t i,∀ y∈mask t i,x≠y →
    (sixChordFact% Erdos556External.C13CliqueSixChordBudget.crossing) x y ∨
    (sixChordFact% Erdos556External.C13CliqueSixChordBudget.crossing) y x := by decide +kernel

private theorem bounded (M : Shortest G f 6) (long : 11≤M.length) (t : Fin 6)
    (found : ∀ x∈present M long,x.1.val+x.2.val<t.val) : (present M long).card≤chordCap t := by
  classical
  let I := (Finset.univ : Finset (Fin 7)).filter (fun i=>i.val<chordCap t)
  let Z (i : Fin 7) := (mask t i).filter (fun x=>touch M long x.1 x.2)
  have sub : present M long⊆I.biUnion Z := by
    intro x hx
    obtain ⟨i,hi⟩ := cover t x (found x hx)
    have used : i.val<chordCap t := by
      by_contra silent
      simp [mask,silent] at hi
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,used⟩,
      Finset.mem_filter.mpr ⟨hi,(Finset.mem_filter.mp hx).2⟩⟩
  have group (i : Fin 7) : (Z i).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨inX,xEdge⟩ := Finset.mem_filter.mp hx
    obtain ⟨inY,yEdge⟩ := Finset.mem_filter.mp hy
    by_contra diff
    rcases incompatibility t i x inX y inY diff with cross|cross
    · exact (sixChordFact% Erdos556External.C13CliqueSixChordBudget.incompatible) M long cross xEdge yEdge
    exact (sixChordFact% Erdos556External.C13CliqueSixChordBudget.incompatible) M long cross yEdge xEdge
  have index : I.card=chordCap t := by
    have numeric : ∀ t : Fin 6,
        ((Finset.univ : Finset (Fin 7)).filter (fun i=>i.val<chordCap t)).card=chordCap t := by decide +kernel
    exact numeric t
  have upper := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  have count := Finset.sum_le_sum (s:=I) (fun i _=>group i)
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,index] at count
  exact upper.trans count

private theorem path_edges_with_counts (M : Shortest G f 6) (long : 11≤M.length) :
    G.edgeCountIn (pathSet M).toList≤M.length+(present M long).card := by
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
    rw [C13CliqueTenRowLedger.by_image,Finset.card_eq_sum_ones,Finset.sum_filter]
  simp_rw [rowPair] at diagonal
  have paired : E.card=∑ i : Fin (p+1),∑ j : Fin (p+1),if adj (i,j) then 1 else 0 := by
    unfold E
    rw [Finset.card_eq_sum_ones,Finset.sum_filter]
    change (∑ x∈pairs,if adj x then 1 else 0)=_
    rw [show pairs=(Finset.univ : Finset (Fin (p+1)))×ˢFinset.univ by simp [pairs],
      Finset.sum_product]
  let consecutive : Fin p ↪ Fin (p+1) × Fin (p+1) :=
    ⟨fun i=>(i.castSucc,i.succ),fun _ _ same=>Fin.castSucc_injective _ (congrArg Prod.fst same)⟩
  let chordMap : Fin 5 × Fin 5 ↪ Fin (p+1) × Fin (p+1) :=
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
    have space : d.1.val+(p-d.2.val)≤4 := by
      by_contra! tooFar
      exact chord M d.1 d.2 (by omega) (by omega) edge
    let a : Fin 5 := ⟨d.1.val,by omega⟩
    let b : Fin 5 := ⟨p-d.2.val,by omega⟩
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
  have doubled : E.card=2*G.edgeCountIn P.toList := paired.trans diagonal
  rw [doubled] at cardWhole
  have sizeEq : G.edgeCountIn P.toList=up.card := by omega
  change G.edgeCountIn P.toList≤p+(present M long).card
  rw [sizeEq]
  omega

theorem paid (M : Shortest G f 6) (long : 11≤M.length) :
    ∃ t : Fin 6,G.edgeCountIn (pathSet M).toList≤M.length+chordCap t ∧
      (t=0 ∨ ∃ a c : Fin 5,a.val+c.val+1=t.val ∧ touch M long a c) := by
  classical
  by_cases any : (present M long).Nonempty
  · obtain ⟨⟨a,c⟩,which,maximal⟩ := Finset.exists_max_image (present M long) (fun x=>x.1.val+x.2.val) any
    have h := (Finset.mem_filter.mp ((Finset.mem_filter.mp which).1)).2
    change a.val+c.val≤4 at h
    let t : Fin 6 := ⟨a.val+c.val+1,by omega⟩
    have slots := bounded M long t (fun x hx=>by have le := maximal x hx;change x.1.val+x.2.val≤a.val+c.val at le;change x.1.val+x.2.val<a.val+c.val+1;omega)
    exact ⟨t,(path_edges_with_counts M long).trans (Nat.add_le_add_left slots _),
      Or.inr ⟨a,c,rfl,(Finset.mem_filter.mp which).2⟩⟩
  have empty : present M long=∅ := Finset.not_nonempty_iff_eq_empty.mp any
  have price := path_edges_with_counts M long
  rw [empty,Finset.card_empty] at price
  exact ⟨0,price,Or.inl rfl⟩

#print axioms paid
end Erdos556External.C13SixChordCount
