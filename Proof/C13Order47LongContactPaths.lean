module
import all C13Order45ChordRoutes
import all C13Order45TuranReturn

/-! Christian Hissibini, private. The witness ranges over five contacts on
one prescribed return. Paths outside the return are supplied by the real
exterior, and the witness reconnects them using the two fixed clique anchors. -/
namespace Erdos556External.C13Order47LongContactPaths

open RamseyC12 C13PathsOnDisjointSets C13CliqueRestrictedEar
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior light)
open C13SmallCliqueEarGeometry (slots witnessed separated)
open C13SmallCliqueMarkedBlocks (clique threshold)
open C12ShortCircumference (relation)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def len (mode : Fin 5) : Nat := (#[16,16,17,18,16] : Array Nat)[mode.val]?.getD 16
def crown (mode : Fin 5) : Fin 3 := (#[0,1,2,2,2] : Array (Fin 3))[mode.val]?.getD 0
def ret (mode : Fin 5) : Nat := (#[4,3,2,2,2] : Array Nat)[mode.val]?.getD 2

private def compatible (mode : Fin 5) (i j : Nat) : Prop :=
  i<j → j-i≠11 ∧ ¬(i+3≤j ∧ j-i≤len mode+2-threshold (crown mode))

private instance (mode : Fin 5) (i j : Nat) : Decidable (compatible mode i j) := by
  unfold compatible
  infer_instance

private def rows (mode : Fin 5) : Finset (Finset Nat) :=
  ((Finset.range (len mode+1)).powersetCard 5).filter
    (fun A=>∀ i∈A,∀ j∈A,compatible mode i j)

private def witnesses (mode : Fin 5) (i j : Nat) (r : Fin 5) : Prop :=
  i≠j ∧ 0<r.val ∧ r.val<clique (crown mode) ∧
    (len mode-C13Order45ChordRoutes.distance i j)+2+r.val+ret mode+2=13

private instance (mode : Fin 5) (i j : Nat) (r : Fin 5) : Decidable (witnesses mode i j r) := by
  unfold witnesses
  infer_instance

private def catalogue (p : Nat) : Finset (Finset Nat) :=
  {{0,1,2,p-2,p-1},{0,1,2,p-2,p},{0,1,2,p-1,p},{0,1,p-3,p-2,p-1},
   {0,1,p-2,p-1,p},{0,2,p-2,p-1,p},{1,2,3,p-1,p},{1,2,p-2,p-1,p}}

private theorem complete (m : Fin 5) : rows m=catalogue (len m) := by
  fin_cases m <;> decide +kernel

private theorem pairs : ∀ m : Fin 5,∀ A∈catalogue (len m),∀ B∈catalogue (len m),
    ∃ i∈A,∃ j∈B,∃ r : Fin 5,witnesses m i j r := by decide +kernel

private theorem table (m : Fin 5) {A B : Finset Nat} (a : A∈rows m) (b : B∈rows m) :
    ∃ i∈A,∃ j∈B,∃ r : Fin 5,witnesses m i j r := by
  rw [complete] at a b
  exact pairs m A a B b

private theorem closeLine {n : Nat} {G : Graph n} (T : Triangular G)
    (avoid : ¬G.ContainsCycle 13) {z : Fin n} (hz : z∈exterior T)
    {i j : Nat} (hi : i∈slots T.route z) (hj : j∈slots T.route z) (len : j-i=11) : False := by
  obtain ⟨i,rfl,first⟩ := (witnessed T.route z i).mp hi
  obtain ⟨j,rfl,last⟩ := (witnessed T.route z j).mp hj
  obtain ⟨P⟩ := C13Order45ChordRoutes.line T i j
  let point : On (relation G) 0 z z {z} :=
    ⟨RamseyC9.Graph.SimplePath.single (relation G) z,fun _=>rfl⟩
  have out := (priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.off_path) hz
  have apart : Disjoint (Set.range T.route.route.path.vertex) ({z} : Set (Fin n)) := by
    apply Set.disjoint_left.mpr
    intro u uLine uPoint
    have eq : u=z := uPoint
    exact out (eq ▸ uLine)
  have cycle := closes G (connect P point apart ((relation G).symmetric last)) first
  have exactLen : C13Order45ChordRoutes.distance i.val j.val+1+0+1=13 := by
    unfold C13Order45ChordRoutes.distance
    omega
  exact avoid (exactLen ▸ cycle)

private theorem belongs {n : Nat} {G : Graph n} (T : Triangular G) {mode : Fin 5}
    (length : T.route.length=len mode) (tag : T.a=crown mode) (avoid : ¬G.ContainsCycle 13)
    {z : Fin n} (hz : z∈exterior T) {S : Finset Nat} (sub : S⊆slots T.route z) (size : S.card=5) :
    S∈rows mode := by
  classical
  have along : S⊆Finset.range (len mode+1) := by
    intro i hi
    obtain ⟨j,rfl,_⟩ := (witnessed T.route z i).mp (sub hi)
    exact Finset.mem_range.mpr (by have := j.isLt;omega)
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨along,size⟩,?_⟩
  intro i hi j hj less
  refine ⟨closeLine T avoid hz (sub hi) (sub hj),?_⟩
  rintro ⟨gap,short⟩
  have outC := (priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) hz
  have outP := (priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.off_path) hz
  have bound := separated T.route outC outP (sub hi) (sub hj) gap
  have tagEq := congrArg threshold tag
  have range : threshold (crown mode)≤len mode+2 :=
    (by decide : ∀ m : Fin 5,threshold (crown m)≤len m+2) mode
  omega

private theorem detourOrdered {n : Nat} {G : Graph n} (T : Triangular G)
    (i j : Fin (T.route.length+1)) (gap : i.val<j.val) {r : Nat}
    (pos : 0<r) (room : r<clique T.a) :
    Nonempty (On (relation G) ((T.route.length-(j.val-i.val))+2+r)
      (T.route.route.path.vertex i) (T.route.route.path.vertex j)
      (Set.range T.route.route.path.vertex ∪ Set.range T.vertices)) := by
  let p := T.route.length
  let line := T.route.route.path
  let last := Fin.last p
  let I := C13CliqueRestrictedEar.Interval line 0 i
  let J := C13CliqueRestrictedEar.Interval line j last
  let K := Set.range T.vertices
  let low := segment line 0 i (by simp)
  let left : On (relation G) (i.val-0) (line.vertex i) (line.vertex 0) I :=
    ⟨low.path.reverse,fun k=>low.contained (Fin.rev k)⟩
  let tail := segment line j last (by change j.val≤p;have := j.isLt;omega)
  let right : On (relation G) (last.val-j.val) (line.vertex last) (line.vertex j) J :=
    ⟨tail.path.reverse,fun k=>tail.contained (Fin.rev k)⟩
  obtain ⟨P,inK⟩ := (relation G).clique_paths (length:=r) T.vertices T.vertices.injective
    T.complete T.route.route.a T.route.route.b T.route.route.distinct (by omega) (by omega)
  let inner : On (relation G) r (T.vertices T.route.route.a) (T.vertices T.route.route.b) K :=
    ⟨P,fun k=>by obtain ⟨a,eq⟩ := inK k;exact ⟨a,eq.symm⟩⟩
  have isDisjoint {a b : Fin (p+1)} : Disjoint (C13CliqueRestrictedEar.Interval line a b) K :=
    Set.disjoint_left.mpr (by rintro _ ⟨z,_,_,rfl⟩ share;exact T.route.route.exterior z share)
  have near : (relation G).Adj (line.vertex 0) (T.vertices T.route.route.a) := by
    rw [show line.vertex 0=T.route.route.x from line.first]
    exact T.route.route.first
  have far : (relation G).Adj (T.vertices T.route.route.b) (line.vertex last) := by
    apply (relation G).symmetric
    rw [show last=Fin.last p from rfl,line.last]
    exact T.route.route.last
  let start := connect left inner isDisjoint near
  have apart : Disjoint (I∪K) J := by
    apply Set.disjoint_left.mpr
    intro z hz hzJ
    rcases hz with atI|atK
    · exact Set.disjoint_left.mp (C13CliqueRestrictedEar.disjoint line 0 i j last gap) atI hzJ
    exact Set.disjoint_left.mp isDisjoint hzJ atK
  let P := connect start right apart far
  have size : (i.val-0)+1+r+1+((last : Fin (p+1)).val-j.val)=
      (p-(j.val-i.val))+2+r := by dsimp [last,p];have := j.isLt;omega
  refine size ▸ ⟨⟨P.path,fun k=>?_⟩⟩
  rcases P.contained k with (atI|atK)|atJ
  · obtain ⟨a,_,_,eq⟩ := atI
    exact .inl ⟨a,eq⟩
  · exact .inr atK
  obtain ⟨b,_,_,eq⟩ := atJ
  exact .inl ⟨b,eq⟩

private theorem detour {n : Nat} {G : Graph n} (T : Triangular G)
    (i j : Fin (T.route.length+1)) (ne : i.val≠j.val) {r : Nat}
    (pos : 0<r) (room : r<clique T.a) :
    Nonempty (On (relation G) ((T.route.length-C13Order45ChordRoutes.distance i.val j.val)+2+r)
      (T.route.route.path.vertex i) (T.route.route.path.vertex j)
      (Set.range T.route.route.path.vertex ∪ Set.range T.vertices)) := by
  by_cases left : i.val<j.val
  · rw [show C13Order45ChordRoutes.distance i.val j.val=j.val-i.val by
      unfold C13Order45ChordRoutes.distance;omega]
    exact detourOrdered T i j left pos room
  have right : j.val < i.val := by omega
  rw [show C13Order45ChordRoutes.distance i.val j.val=i.val-j.val by
    unfold C13Order45ChordRoutes.distance;omega]
  obtain ⟨P⟩ := detourOrdered T j i right pos room
  exact ⟨⟨P.path.reverse,fun k=>P.contained (Fin.rev k)⟩⟩

theorem noReturn {n : Nat} {G : Graph n} (T : Triangular G) (mode : Fin 5)
    (length : T.route.length=len mode) (tag : T.a=crown mode) (avoid : ¬G.ContainsCycle 13)
    {x y : Fin n} (hx : x∈exterior T) (hy : y∈exterior T)
    (xSlots : 5≤(slots T.route x).card) (ySlots : 5≤(slots T.route y).card)
    (P : On (relation G) (ret mode) x y (↑(exterior T) : Set (Fin n))) : False := by
  obtain ⟨A,subA,szA⟩ := Finset.exists_subset_card_eq xSlots
  obtain ⟨B,subB,szB⟩ := Finset.exists_subset_card_eq ySlots
  obtain ⟨i,hi,j,hj,r,ne,pos,room,total⟩ :=
    table mode (belongs T length tag avoid hx subA szA) (belongs T length tag avoid hy subB szB)
  obtain ⟨i,rfl,linkA⟩ := (witnessed T.route x i).mp (subA hi)
  obtain ⟨j,rfl,linkB⟩ := (witnessed T.route y j).mp (subB hj)
  obtain ⟨Q⟩ := detour T i j ne pos (tag.symm ▸ room)
  have apart : Disjoint (Set.range T.route.route.path.vertex∪Set.range T.vertices)
      (↑(exterior T) : Set (Fin n)) := by
    apply Set.disjoint_left.mpr
    intro z inside hz
    rcases inside with atLine|atCrown
    · exact (priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.off_path) hz atLine
    exact (priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) hz atCrown
  let reverse : On (relation G) (ret mode) y x (↑(exterior T) : Set (Fin n)) :=
    ⟨P.path.reverse,fun k=>P.contained (Fin.rev k)⟩
  have size : ((T.route.length-C13Order45ChordRoutes.distance i.val j.val)+2+r.val)+1+ret mode+1=13 := by
    omega
  exact avoid (size ▸ closes G (connect Q reverse apart ((relation G).symmetric linkB)) linkA)

#print axioms noReturn
end Erdos556External.C13Order47LongContactPaths
