module
import all C13ColourSmallCliqueCoreFrontier

/-! Christian Hissibini, private. Pairs of crossing chords can replace
two disjoint portions of the actual return. The small packing tables
count the remaining chords by groups of mutually incompatible pairs. -/
namespace Erdos556External.C13SmallCliqueChordCap

open RamseyC12 C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliqueMarkedBlocks (clique threshold)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def data : Array (Array (List (List Nat))) :=
#[
  #[
    [[0],[1,16],[2,8],[3,9],[4,10],[5,11],[6,12],[7,13],[14,19],[17,32],[18,24],[20,25],[21,26],[27,33],[28,34],[35,40],[41,56],[42,48],[49]],
    [[0],[1,16],[2,8],[3,9],[4,10],[5,11],[6,12],[7,13],[14,18],[17,32],[19,24],[20,25],[21,26],[27,33],[28,34],[35,40],[41,56],[42,48],[49]],
    [[0],[4,8],[1,16],[35,41,56],[28,34,49],[14,20,26],[3,9,24],[7,13,19],[2,17,32],[27,42,48],[6,21],[12,18,33],[5,11],[10,25,40]],
    [[0],[1,16],[2,8],[3,9,24],[4,10,25],[5,11,17],[6,12,18],[7,13,19],[14,20,26],[21,27,32],[28,33,48],[34,40],[35,41,56],[42],[49]],
    [[0],[1,16],[8,2],[9,3,24],[10,49],[14,17],[21,35,7],[28,42,56],[11,25,6],[13,18,41],[20,34,48],[27,4,32],[12,26,40],[19,33,5]],
    [[0],[1,16],[2,8],[3,9,24],[4,10,25,40],[5,11,17,32],[6,12,18,33],[7,13,19,34],[14,20,26,41],[21,27,42,48],[28,49],[35,56]],
    [[0],[1,16],[2,8],[3,9,24],[4,10,25,40],[5,11,17,32],[6,12,18,33],[7,13,19,34],[14,20,26,41],[21,27,42,48],[28,49],[35,56]],
    [[0],[1,16],[2,8],[3,9,24],[4,10,25,40],[5,11,17,32],[6,12,18,33],[7,13,19,34],[14,20,26,41],[21,27,42,48],[28,49],[35,56]],
    [[0],[1,16],[2,8],[3,9,24],[4,10,25,40],[5,11,17,32],[6,12,18,33,48],[7,13,19,34,49],[14,20,26,41,56],[21,27,42],[28],[35]],
    [[0],[1,16],[2,8],[3,9,24],[4,10,25,40],[5,11,17,32],[6,12,18,33,48],[7,13,19,34,49],[14,20,26,41,56],[21,27,42],[28],[35]],
    [[0],[1,16],[2,8],[3,9,24],[4,10,25,40],[5,11,17,32],[6,12,18,33,48],[7,13,19,34,49],[14,20,26,41,56],[21,27,42],[28],[35]],
    [[0],[1,16],[2,8],[3,9,24],[4,10,25,40],[5,11,17,32],[6,12,18,33,48],[7,13,19,34,49],[14,20,26,41,56],[21,27,42],[28],[35]]
  ],
  #[
    [[0],[1,16],[2,8],[3,9],[4,10],[5,11],[6,12],[13,17],[18,24],[19,25],[20,26],[27,32],[33,48],[34,40],[41]],
    [[0],[5,8],[1,40],[27,33,48],[20,26,41],[13,19,34],[6,12,18],[3,9,24],[2,17,32],[4,10,16],[11,25]],
    [[0],[2,8],[1,16],[4,9,24],[20,26,41],[13,19,34],[11,17,40],[27,33,48],[5,10,25],[6,12,18],[3,32]],
    [[0],[1,16],[8,2],[9,3,24],[10,4,25],[17,11,32],[18,5,33],[12,26,40],[19,6,34],[13,27,41],[20,48]],
    [[0],[1,16],[2,8],[3,9,24],[4,10,25,40],[5,11,17,32],[6,12,18,33],[13,19,34],[20,26,41],[27,48]],
    [[0],[1,16],[2,8],[3,9,24],[4,10,25,40],[5,11,17,32],[6,12,18,33],[13,19,34,48],[20,26,41],[27]],
    [[0],[1,16],[2,8],[3,9,24],[4,10,25,40],[5,11,17,32],[6,12,18,33],[13,19,34,48],[20,26,41],[27]],
    [[0],[1,16],[2,8],[3,9,24],[4,10,25,40],[5,11,17,32],[6,12,18,33,48],[13,19,34],[20,26,41],[27]],
    [[0],[1,16],[2,8],[3,9,24],[4,10,25,40],[5,11,17,32],[6,12,18,33,48],[13,19,34],[20,26,41],[27]],
    [[0],[1,16],[2,8],[3,9,24],[4,10,25,40],[5,11,17,32],[6,12,18,33,48],[13,19,34],[20,26,41],[27]],
    [[0],[1,16],[2,8],[3,9,24],[4,10,25,40],[5,11,17,32],[6,12,18,33,48],[13,19,34],[20,26,41],[27]],
    [[0],[1,16],[2,8],[3,9,24],[4,10,25,40],[5,11,17,32],[6,12,18,33,48],[13,19,34],[20,26,41],[27]]
  ],
  #[
    [[0],[1,16],[2,8],[3,9,24],[4,10,25],[5,11,17],[12,18,33],[19,32],[26,40]],
    [[40,26,11],[33,19,4],[32,18,12],[25,10,5],[24,9,3],[17,2],[16,1],[8],[0]],
    [[0],[1,16],[2,8],[3,9,24],[4,10,25],[5,11,17],[12,18,32],[19,33],[26,40]],
    [[0],[1,16],[2,8],[3,9,24],[4,10,25,40],[5,11,17,32],[12,18,33],[19],[26]],
    [[0],[1,16],[2,8],[3,9,24],[4,10,25,40],[5,11,17,32],[12,18,33],[19],[26]],
    [[0],[1,16],[2,8],[3,9,24],[4,10,25,40],[5,11,17,32],[12,18,33],[19],[26]],
    [[0],[1,16],[2,8],[3,9,24],[4,10,25,40],[5,11,17,32],[12,18,33],[19],[26]],
    [[0],[1,16],[2,8],[3,9,24],[4,10,25,40],[5,11,17,32],[12,18,33],[19],[26]],
    [[0],[1,16],[2,8],[3,9,24],[4,10,25,40],[5,11,17,32],[12,18,33],[19],[26]],
    [[0],[1,16],[2,8],[3,9,24],[4,10,25,40],[5,11,17,32],[12,18,33],[19],[26]],
    [[0],[1,16],[2,8],[3,9,24],[4,10,25,40],[5,11,17,32],[12,18,33],[19],[26]],
    [[0],[1,16],[2,8],[3,9,24],[4,10,25,40],[5,11,17,32],[12,18,33],[19],[26]]
  ]
]
private def groups (a : Fin 3) (q : Fin 12) : List (List Nat) :=
  ((data[a.val]?.getD #[])[q.val]?.getD [])

def cap (a : Fin 3) (q : Fin 12) : Nat := (groups a q).length

def possible (t c : Nat) : Bool := decide (c/8+c%8 ≤ t-2)

def crosses (t p x y : Nat) : Prop :=
  x/8 < y/8 ∧ y%8 < x%8 ∧ y/8+x%8 < p ∧
    3 ≤ y/8-x/8+(x%8-y%8) ∧ y/8-x/8+(x%8-y%8) ≤ p+2-t

instance (t p x y : Nat) : Decidable (crosses t p x y) := by unfold crosses;infer_instance

private def check (a : Fin 3) (q : Fin 12) : Bool :=
  let G := groups a q
  let t := threshold a
  let p := q.val+11
  ((List.range 64).all (fun c=>!possible t c || G.any (fun g=>g.contains c))) &&
    G.all (fun g=>g.all (fun x=>g.all (fun y=>decide (x=y ∨ crosses t p x y ∨ crosses t p y x))))

private theorem checked : ∀ a : Fin 3,∀ q : Fin 12,check a q=true := by decide +kernel

variable {n : Nat} {G : Graph n}

private def left (T : Triangular G) (x : Nat) : Fin (T.route.length+1) :=
  ⟨(x/8)%(T.route.length+1),Nat.mod_lt _ (by omega)⟩

private def right (T : Triangular G) (x : Nat) : Fin (T.route.length+1) :=
  ⟨T.route.length-x%8,by omega⟩

private def touches (T : Triangular G) (c : Nat) : Prop :=
  G.adj (T.route.route.path.vertex (left T c)) (T.route.route.path.vertex (right T c))=true

instance (T : Triangular G) (c : Nat) : Decidable (touches T c) := by unfold touches;infer_instance

private theorem conflict (T : Triangular G) {x y : Nat} (xRoom : x/8+x%8 ≤ threshold T.a-2)
    (yRoom : y/8+y%8 ≤ threshold T.a-2) (cross : crosses (threshold T.a) T.route.length x y)
    (one : touches T x) (two : touches T y) : False := by
  obtain ⟨ab,dc,fit,down,up⟩ := cross
  have tUpper : threshold T.a ≤ 9 := by unfold threshold C13SmallCliqueMarkedBlocks.base;have := T.a.isLt;omega
  have long := T.long
  let M := T.route
  let P := M.route.path
  let a := left T x
  let b := left T y
  let c := right T x
  let d := right T y
  have ha : a.val=x/8 := Nat.mod_eq_of_lt (by omega)
  have hb : b.val=y/8 := Nat.mod_eq_of_lt (by omega)
  have hc : c.val=T.route.length-x%8 := rfl
  have hd : d.val=T.route.length-y%8 := rfl
  have same : M.length=T.route.length := rfl
  have lt₁ : a.val < b.val := by omega
  have lt₂ : b.val < c.val := by omega
  have lt₃ : c.val < d.val := by omega
  let A := segment P 0 a (Nat.zero_le _)
  let B := segment P b c (by omega)
  let C := segment P d (Fin.last M.length) (Nat.le_of_lt_succ d.isLt)
  let B' : On (relation G) (c.val-b.val) (P.vertex c) (P.vertex b) (Interval P b c) :=
    ⟨B.path.reverse,fun i=>by simpa only [RamseyC9.Graph.SimplePath.reverse] using B.contained i.rev⟩
  have dis₁ : Disjoint (Interval P 0 a) (Interval P b c) := disjoint P 0 a b c lt₁
  have dis₂ : Disjoint (Interval P 0 a∪Interval P b c) (Interval P d (Fin.last M.length)) :=
    Set.disjoint_union_left.mpr ⟨disjoint P 0 a d (Fin.last M.length) (by omega),
      disjoint P b c d (Fin.last M.length) lt₃⟩
  let Q := connect (connect A B' dis₁ one) C dis₂ two
  let k := a.val-0+1+(c.val-b.val)+1+(M.length-d.val)
  let path : (relation G).SimplePath k M.route.x M.route.y := Q.path.reframe P.first P.last
  have clean (i : Fin (k+1)) : path.vertex i∉Set.range T.vertices := by
    rcases Q.contained i with (⟨j,_,_,eq⟩|⟨j,_,_,eq⟩)|⟨j,_,_,eq⟩ <;> exact eq ▸ M.route.exterior j
  have large : threshold T.a ≤ k := by dsimp [k];omega
  have brief : k < M.length := by dsimp [k];omega
  have impossible := M.minimal k large ⟨M.route.x,M.route.y,M.route.a,M.route.b,M.route.distinct,
    M.route.first,M.route.last,path,clean⟩
  omega

def present (T : Triangular G) : Finset Nat :=
  (Finset.range 64).filter (fun c=>possible (threshold T.a) c=true ∧ touches T c)

private theorem packed (T : Triangular G) (q : Fin 12) (length : q.val+11=T.route.length) :
    (present T).card ≤ cap T.a q := by
  classical
  let C := (groups T.a q).toFinset
  let S (L : List Nat) := L.toFinset∩present T
  have report := Bool.and_eq_true_iff.mp (checked T.a q)
  have coverage : present T ⊆ C.biUnion S := by
    intro x hx
    obtain ⟨r,poss,_⟩ := Finset.mem_filter.mp hx
    have scan := List.all_eq_true.mp report.1 x (List.mem_range.mpr (Finset.mem_range.mp r))
    rw [poss,Bool.not_true,Bool.false_or] at scan
    obtain ⟨L,here,inside⟩ := List.any_eq_true.mp scan
    exact Finset.mem_biUnion.mpr ⟨L,List.mem_toFinset.mpr here,
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.contains_iff_mem.mp inside),hx⟩⟩
  have per (L : List Nat) (hL : L∈C) : (S L).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨xL,xP⟩ := Finset.mem_inter.mp hx
    obtain ⟨yL,yP⟩ := Finset.mem_inter.mp hy
    have xInc := (Finset.mem_filter.mp xP).2
    have yInc := (Finset.mem_filter.mp yP).2
    have xFit : x/8+x%8 ≤ threshold T.a-2 := of_decide_eq_true xInc.1
    have yFit : y/8+y%8 ≤ threshold T.a-2 := of_decide_eq_true yInc.1
    have hits := List.all_eq_true.mp (List.all_eq_true.mp report.2 L (List.mem_toFinset.mp hL)) x
      (List.mem_toFinset.mp xL)
    have choice : x=y ∨ crosses (threshold T.a) (q.val+11) x y ∨ crosses (threshold T.a) (q.val+11) y x :=
      of_decide_eq_true (List.all_eq_true.mp hits y (List.mem_toFinset.mp yL))
    rw [length] at choice
    rcases choice with eq|ab|ba
    · exact eq
    · exact (conflict T xFit yFit ab xInc.2 yInc.2).elim
    exact (conflict T yFit xFit ba yInc.2 xInc.2).elim
  have count := (Finset.card_le_card coverage).trans Finset.card_biUnion_le
  have bound := Finset.sum_le_sum (s:=C) per
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at bound
  exact count.trans (bound.trans (List.toFinset_card_le _))

noncomputable def pathSet (T : Triangular G) : Finset (Fin n) :=
  Finset.univ.map ⟨T.route.route.path.vertex,T.route.route.path.injective⟩

theorem paidWith (T : Triangular G) (b : Nat) (bound : (present T).card≤b) :
    G.edgeCountIn (pathSet T).toList ≤ T.route.length+b := by
  classical
  let p := T.route.length
  let V : Fin (p+1) ↪ Fin n := ⟨T.route.route.path.vertex,T.route.route.path.injective⟩
  let P := pathSet T
  let F := G.induced V V.injective
  have perm : ((List.finRange (p+1)).map V).Perm P.toList := by
    change ((List.finRange (p+1)).map V).Perm (Finset.univ.map V).toList
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map V.injective) (Finset.nodup_toList _)).mpr
    intro x
    constructor
    · intro h
      obtain ⟨i,_,eq⟩ := List.mem_map.mp h
      exact Finset.mem_toList.mpr (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,eq⟩)
    intro h
    obtain ⟨i,_,eq⟩ := Finset.mem_map.mp (Finset.mem_toList.mp h)
    exact List.mem_map.mpr ⟨i,List.mem_finRange i,eq⟩
  have same := G.edgeCountIn_induced V V.injective (List.finRange (p+1))
  rw [Graph.edgeCountIn_finRange,G.edgeCountIn_perm perm] at same
  rw [←same]
  let E := (RamseyC9.edgePairs (p+1)).filter (fun ij=>F.adj ij.1 ij.2)
  change E.length ≤ p+b
  have nodup := ((blocksFact% RamseyC9.edgePairs_nodup) (p+1)).filter (fun ij=>F.adj ij.1 ij.2)
  have once : E.Nodup := nodup
  rw [←List.toFinset_card_of_nodup once]
  let C : Fin p ↪ Fin (p+1)×Fin (p+1) :=
    ⟨fun i=>(i.castSucc,i.succ),fun i j eq=>Fin.castSucc_injective _ (congrArg Prod.fst eq)⟩
  let D (c : Nat) : Fin (p+1)×Fin (p+1) := (left T c,right T c)
  have cover : E.toFinset⊆(Finset.univ.map C)∪((present T).image D) := by
    intro ij mem
    obtain ⟨pair,edge⟩ := List.mem_filter.mp (List.mem_toFinset.mp mem)
    have ordered := RamseyC9.edgePairs_lt_of_mem pair
    change ij.1.val < ij.2.val at ordered
    have fit := ij.2.isLt
    by_cases close : ij.1.val+1=ij.2.val
    · apply Finset.mem_union_left
      let z : Fin p := ⟨ij.1.val,by omega⟩
      exact Finset.mem_map.mpr ⟨z,Finset.mem_univ _,Prod.ext (Fin.ext rfl) (Fin.ext close)⟩
    have legal := C13SmallCliqueEarGeometry.chord T.route (i:=ij.1) (j:=ij.2) (by omega) edge
    have high : threshold T.a ≤ 9 := by unfold threshold C13SmallCliqueMarkedBlocks.base;have := T.a.isLt;omega
    let x := 8*ij.1.val+(p-ij.2.val)
    have xL : x/8=ij.1.val := by dsimp [x];omega
    have xR : x%8=p-ij.2.val := by dsimp [x];omega
    have leftEq : left T x=ij.1 := Fin.ext (by change (x/8)%(p+1)=ij.1.val;rw [xL,Nat.mod_eq_of_lt ij.1.isLt])
    have rightEq : right T x=ij.2 := Fin.ext (by change p-x%8=ij.2.val;rw [xR];omega)
    apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨x,?_,Prod.ext leftEq rightEq⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by dsimp [x];omega),decide_eq_true (by rw [xL,xR];exact legal),?_⟩
    unfold touches
    rw [leftEq,rightEq]
    exact edge
  have upper := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  rw [Finset.card_map,Finset.card_univ,Fintype.card_fin] at upper
  exact upper.trans (Nat.add_le_add_left (Finset.card_image_le.trans bound) _)

theorem compatible (T : Triangular G) {x y : Nat} (hx : x∈present T) (hy : y∈present T) :
    ¬crosses (threshold T.a) T.route.length x y := by
  obtain ⟨_,xFit,xTouch⟩ := Finset.mem_filter.mp hx
  obtain ⟨_,yFit,yTouch⟩ := Finset.mem_filter.mp hy
  exact fun hit=>conflict T (of_decide_eq_true xFit) (of_decide_eq_true yFit) hit xTouch yTouch

theorem paid (T : Triangular G) (q : Fin 12) (length : q.val+11=T.route.length) :
    G.edgeCountIn (pathSet T).toList≤T.route.length+cap T.a q :=
  paidWith T _ (packed T q length)

#print axioms paid
end Erdos556External.C13SmallCliqueChordCap
