module
import all C13SmallCliquePhysicalCut

/-! Christian Hissibini, private. Exact attachment losses forced by
alternating returns in the physical cut of the small-clique branch. -/
namespace Erdos556External.C13SmallCliqueCoreDebits

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (Budget degree exterior marked light paid)
open C13SmallCliqueMarkedBlocks (clique threshold base)
open C13CliqueNineShortBudget (cliqueSet in_clique)
open C13SmallCliqueEarGeometry (slots witnessed)
open C12ShortCircumference (relation)
open scoped Classical
set_option autoImplicit false

variable {n : Nat} {G : Graph n}

private theorem out_clique {T : Triangular G} {x : Fin n} (out : x∈exterior T) :
    x∉Set.range T.vertices := by
  intro hit
  exact (Finset.mem_compl.mp out) (Finset.mem_union_left _ ((in_clique T.vertices _).mpr hit))

private theorem off_path {T : Triangular G} {x : Fin n} (out : x∈exterior T) :
    x∉Set.range T.route.route.path.vertex := by
  rintro ⟨i,rfl⟩
  exact (Finset.mem_compl.mp out) (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩))

private theorem mark_sub (T : Triangular G) : marked T ⊆ exterior T := Finset.filter_subset _ _

private theorem light_sub (T : Triangular G) : light T ⊆ exterior T := Finset.sdiff_subset

private theorem corePath (T : Triangular G) (B : Budget G (marked T) (light T) (degree T.a))
    {q : Nat} (fit : q < 2*degree T.a) {z : Fin n}
    (target : z∈(if q%2=0 then B.core.left else B.core.right)) :
    ∃ x∈marked T, Nonempty (On (relation G) q x z (↑(exterior T) : Set (Fin n))) := by
  have sep : Disjoint (marked T) (light T) :=
    Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have dx (x : Fin n) (hx : x∈B.core.left) : degree T.a≤(C13CliqueTenRowLedger.row G B.core.right x).card := by
    have bound := B.core.liveLeft x hx
    omega
  have dy (y : Fin n) (hy : y∈B.core.right) : degree T.a≤(C13CliqueTenRowLedger.row G B.core.left y).card := by
    have bound := B.core.liveRight y hy
    omega
  obtain ⟨x,hx,⟨P⟩⟩ := C13SmallCliqueAlternatingCore.returns
    (sep.mono B.core.left_sub B.core.right_sub) (degree T.a) dx dy q fit target
  have inside (i : Fin (q+1)) : P.path.vertex i∈exterior T := by
    rcases Finset.mem_union.mp (P.contained i) with left|right
    · exact mark_sub T (B.core.left_sub left)
    exact light_sub T (B.core.right_sub right)
  exact ⟨x,B.core.left_sub hx,⟨⟨P.path,inside⟩⟩⟩

private theorem anchors (T : Triangular G) {x : Fin n} (mark : x∈marked T) (c : Fin (clique T.a)) :
    ∃ j, j≠c ∧ G.adj x (T.vertices j)=true := by
  have room := (Finset.mem_filter.mp mark).2
  obtain ⟨j,inc,fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({c} : Finset (Fin (clique T.a))).card < (attachments G T.vertices x).card by
      rw [Finset.card_singleton]
      omega)
  exact ⟨j,Finset.notMem_singleton.mp fresh,attached inc⟩

private theorem blocked (T : Triangular G) {q : Nat} {u z : Fin n} (hu : u∈marked T)
    (P : On (relation G) q u z (↑(exterior T) : Set (Fin n)))
    (i : Fin (T.route.length+1)) (edge : G.adj z (T.route.route.path.vertex i)=true) :
    (¬(threshold T.a≤q+1+i.val ∧ q+1+i.val<T.route.length)) ∧
    (¬(threshold T.a≤q+1+(T.route.length-i.val) ∧ q+1+(T.route.length-i.val)<T.route.length)) := by
  let M := T.route
  let R := M.route
  let S := R.path
  have sameLength : M.length=T.route.length := rfl
  have apart (a b : Fin (M.length+1)) :
      Disjoint (↑(exterior T) : Set (Fin n)) (Interval S a b) := by
    apply Set.disjoint_left.mpr
    rintro v hv ⟨j,_,_,eq⟩
    exact off_path (T:=T) hv ⟨j,eq⟩
  constructor
  · rintro ⟨long,short⟩
    obtain ⟨a,ne,first⟩ := anchors T hu R.a
    let A : On (relation G) i.val (S.vertex 0) (S.vertex i) (Interval S 0 i) := by
      simpa only [Fin.val_zero,Nat.sub_zero] using segment S 0 i (Nat.zero_le _)
    let Q : On (relation G) i.val (S.vertex i) (S.vertex 0) (Interval S 0 i) :=
      ⟨A.path.reverse,fun j=>by simpa only [RamseyC9.Graph.SimplePath.reverse] using A.contained j.rev⟩
    let E := connect P Q (apart 0 i) edge
    let W := E.path.reframe rfl S.first
    have clean (j : Fin (q+1+i.val+1)) : W.vertex j∉Set.range T.vertices := by
      rcases E.contained j with ext|⟨s,_,_,eq⟩
      · exact out_clique (T:=T) ext
      exact eq ▸ R.exterior s
    have contradiction := M.minimal _ long ⟨u,R.x,a,R.a,ne,first,R.first,W,clean⟩
    omega
  rintro ⟨long,short⟩
  obtain ⟨a,ne,first⟩ := anchors T hu R.b
  let Q := segment S i (Fin.last M.length) (Nat.le_of_lt_succ i.isLt)
  let E := connect P Q (apart i (Fin.last M.length)) edge
  let W := E.path.reframe rfl S.last
  have clean (j : Fin (q+1+(M.length-i.val)+1)) : W.vertex j∉Set.range T.vertices := by
    rcases E.contained j with ext|⟨s,_,_,eq⟩
    · exact out_clique (T:=T) ext
    exact eq ▸ R.exterior s
  have contradiction := M.minimal _ long ⟨u,R.y,a,R.b,ne,first,R.last,W,clean⟩
  omega

private def permit (a : Fin 3) (p i q : Nat) : Prop :=
  (¬(threshold a≤q+1+i ∧ q+1+i<p)) ∧
  (¬(threshold a≤q+1+(p-i) ∧ q+1+(p-i)<p))

private instance (a : Fin 3) (p i q : Nat) : Decidable (permit a p i q) := by unfold permit;infer_instance

private theorem tableLight : ∀ a : Fin 3,∀ p i : Fin 23,11≤p.val→i.val≤p.val→
    ¬(∀ q : Fin 10,q.val<2*degree a→q.val%2=1→permit a p.val i.val q.val) := by decide +kernel

private theorem tableMarked : ∀ a : Fin 3,∀ p i : Fin 23,11≤p.val→i.val≤p.val→
    (∀ q : Fin 10,q.val<2*degree a→q.val%2=0→permit a p.val i.val q.val)→
      a=1 ∧ (i.val=0 ∨ i.val=p.val) := by decide +kernel

structure Debits (T : Triangular G) where
  cut : Budget G (marked T) (light T) (degree T.a)
  markedPositions : ∀ z∈cut.core.left,∀ i∈slots T.route z,T.a=1 ∧ (i=0 ∨ i=T.route.length)
  lightPositions : ∀ z∈cut.core.right,slots T.route z=∅
  lightAnchors : T.a≠1→∀ z∈cut.core.right,(attachments G T.vertices z).card=0

theorem paid (T : Triangular G) (brief : T.route.length≤22) (avoid : ¬G.ContainsCycle 13) :
    Nonempty (Debits T) := by
  classical
  obtain ⟨B⟩ := C13SmallCliquePhysicalCut.paid T avoid
  let p : Fin 23 := ⟨T.route.length,by omega⟩
  have uniform {z : Fin n} {i : Fin (T.route.length+1)} (edge : G.adj z (T.route.route.path.vertex i)=true)
      (q : Fin 10) (fit : q.val<2*degree T.a)
      (target : z∈(if q.val%2=0 then B.core.left else B.core.right)) :
      permit T.a p.val i.val q.val := by
    obtain ⟨u,hu,⟨P⟩⟩ := corePath T B fit target
    exact blocked T hu P i edge
  refine ⟨⟨B,?_,?_,?_⟩⟩
  · intro z hz j hj
    obtain ⟨i,rfl,edge⟩ := (witnessed T.route z j).mp hj
    have top := i.isLt
    exact tableMarked T.a p ⟨i.val,by omega⟩ T.long (by change i.val≤T.route.length;omega)
      (fun q fit even=>uniform edge q fit (by simpa only [even,ite_true] using hz))
  · intro z hz
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨i,rfl,edge⟩ := (witnessed T.route z j).mp hj
    have top := i.isLt
    exact tableLight T.a p ⟨i.val,by omega⟩ T.long (by change i.val≤T.route.length;omega)
      (fun q fit odd=>uniform edge q fit (by
        have off : q.val%2≠0 := by omega
        simpa only [off,ite_false] using hz))
  intro odd z hz
  by_contra! some
  have check : ∀ a : Fin 3,a≠1→threshold a%2=1 ∧ threshold a<2*degree a ∧
      12≤clique a+threshold a ∧ threshold a≤10 := by decide +kernel
  obtain ⟨oddQ,fit,large,small⟩ := check T.a odd
  have off : threshold T.a%2≠0 := by omega
  obtain ⟨u,hu,⟨P⟩⟩ := corePath T B fit (by simpa only [off,ite_false] using hz)
  obtain ⟨a,b,ne,first,last⟩ := distinct_labels (Finset.mem_filter.mp hu).2 (Nat.pos_of_ne_zero some)
  exact avoid (forbidden_length G T.vertices T.complete large small
    ⟨u,z,a,b,ne,first,last,P.path,fun i=>out_clique (T:=T) (P.contained i)⟩)

#print axioms paid
end Erdos556External.C13SmallCliqueCoreDebits
