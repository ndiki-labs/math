module
public meta import Lean.PrivateName
import all C13CliqueSevenNearGeometry
import all C13CliqueSevenPathContacts
import all C13CliqueNineLongBudget

/-! Christian Hissibini, private. Count the two consecutive-triple
groups and remove their non-singleton groups from the marked cut. -/
namespace Erdos556External.C13CliqueSevenNearLedger

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13CliqueSevenOffRows
open C13CliqueSevenNearGeometry C13CliqueSevenTripleTypes
open C13CliqueSevenBandPaths
open C13CliqueSevenPathContacts (ends)
open C13PartitionEdgeLedger (directed diagonal)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

variable {n : Nat} {G : Graph n} {f : Fin 7 ↪ Fin n}

macro "splitNearCore%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueNineLongBudget
    `Erdos556External.C13CliqueNineLongBudget.edge_split))

noncomputable def flank (M : Shortest G f 5) (W : Finset (Fin n)) (left : Bool) : Finset (Fin n) :=
  W.filter (fun x=>0<(attachments G f x).card ∧ Near left M x)

noncomputable def nearSet (M : Shortest G f 5) (W : Finset (Fin n)) : Finset (Fin n) :=
  flank M W true∪flank M W false

noncomputable def largeFlank (M : Shortest G f 5) (W : Finset (Fin n)) (left : Bool) : Finset (Fin n) :=
  if 2≤(flank M W left).card then flank M W left else ∅

noncomputable def removed (M : Shortest G f 5) (W : Finset (Fin n)) : Finset (Fin n) :=
  largeFlank M W true∪largeFlank M W false

def exceptions (j z : Nat) : Nat :=
  if j=0 then if z≤2 then z else 1 else if z=1 then 1 else 0

theorem flank_data (M : Shortest G f 5) {W : Finset (Fin n)} {side : Bool} {z : Fin n}
    (hz : z∈flank M W side) : z∈W ∧ 0<(attachments G f z).card ∧ Near side M z :=
  Finset.mem_filter.mp hz

theorem apart (M : Shortest G f 5) (long : 11≤M.length) (W : Finset (Fin n))
    (out : ∀ z∈W,z∉Set.range f) (off : ∀ z∈W,z∉Set.range M.route.path.vertex) :
    Disjoint (flank M W true) (flank M W false) := by
  apply Finset.disjoint_left.mpr
  intro z left right
  obtain ⟨zW,_,attachedL⟩ := flank_data M left
  obtain ⟨_,_,attachedR⟩ := flank_data M right
  have here : 2∈slots M z := near_left_matches attachedL 2 (by decide +kernel)
  have there : M.length-2∈slots M z := near_right_matches attachedR 7 (by decide +kernel)
  have split := separated (out z zW) (off z zW) here there (by omega)
  omega

theorem unavailable_left (M : Shortest G f 5) (long : 11≤M.length) (W : Finset (Fin n))
    (out : ∀ z∈W,z∉Set.range f) (off : ∀ z∈W,z∉Set.range M.route.path.vertex)
    (right : 2≤(attachments G f M.route.y).card) : flank M W true=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨mem,live,near⟩ := flank_data M hz
  have near : NearLeft M z := near
  have hit := near_left_matches near 2 (by decide +kernel)
  exact can_left_two M long (out _ mem) (off _ mem) live right hit

theorem unavailable_right (M : Shortest G f 5) (long : 11≤M.length) (W : Finset (Fin n))
    (out : ∀ z∈W,z∉Set.range f) (off : ∀ z∈W,z∉Set.range M.route.path.vertex)
    (left : 2≤(attachments G f M.route.x).card) : flank M W false=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨mem,live,near⟩ := flank_data M hz
  have near : NearRight M z := near
  have hit := near_right_matches near 7 (by decide +kernel)
  exact can_right_two M long (out _ mem) (off _ mem) live left hit

theorem small_near (M : Shortest G f 5) (long : 11≤M.length) (W : Finset (Fin n))
    (out : ∀ z∈W,z∉Set.range f) (off : ∀ z∈W,z∉Set.range M.route.path.vertex)
    {z : Fin n} (near : z∈nearSet M W) :
    (attachments G f z).card≤1 := by
  rcases Finset.mem_union.mp near with left|right
  · obtain ⟨inW,_,h⟩ := flank_data M left
    exact no_multiple M long (out _ inW) (off _ inW) h
  obtain ⟨inW,_,h⟩ := flank_data M right
  exact no_multiple M long (out _ inW) (off _ inW) h

theorem removed_subset (M : Shortest G f 5) (W : Finset (Fin n)) : removed M W⊆nearSet M W := by
  have sub (s : Bool) : largeFlank M W s⊆flank M W s := by unfold largeFlank;split <;> simp
  exact Finset.union_subset_union (sub true) (sub false)

theorem count_removed (M : Shortest G f 5) (long : 11≤M.length) (W : Finset (Fin n))
    (out : ∀ z∈W,z∉Set.range f) (off : ∀ z∈W,z∉Set.range M.route.path.vertex) :
    (nearSet M W).card≤(removed M W).card+exceptions (ends M) (nearSet M W).card := by
  classical
  let L := flank M W true
  let R := flank M W false
  let a := L.card
  let b := R.card
  have total : (nearSet M W).card=a+b := Finset.card_union_of_disjoint (apart M long W out off)
  have included (s : Bool) : largeFlank M W s⊆flank M W s := by unfold largeFlank;split <;> simp
  have tally : (removed M W).card=(if 2≤a then a else 0)+(if 2≤b then b else 0) := by
    unfold removed
    rw [Finset.card_union_of_disjoint ((apart M long W out off).mono (included true) (included false))]
    unfold largeFlank
    change (if 2≤a then L else ∅).card+(if 2≤b then R else ∅).card=_
    by_cases ha : 2≤a <;> by_cases hb : 2≤b <;> simp [a,b,ha,hb] at * <;> omega
  have leftSmall : ends M≠0 → a=0 ∨ b=0 := by
    intro some
    unfold ends at some
    by_cases h : 2≤(attachments G f M.route.x).card
    · exact Or.inr (show b=0 by change (flank M W false).card=0;rw [unavailable_right M long W out off h,Finset.card_empty])
    have other : 2≤(attachments G f M.route.y).card := by
      by_contra! no
      rw [ite_eq_right h,ite_eq_right (by omega : ¬2≤(attachments G f M.route.y).card)] at some
      exact some rfl
    exact Or.inl (show a=0 by change (flank M W true).card=0;rw [unavailable_left M long W out off other,Finset.card_empty])
  rw [total,tally]
  unfold exceptions
  by_cases no : ends M=0
  · rw [if_pos no]
    split <;> split <;> split <;> omega
  rw [if_neg no]
  have limited := leftSmall no
  rcases limited with zero|zero <;> split <;> split <;> split <;> omega

theorem removed_no_marked_contact (M : Shortest G f 5) (long : 11≤M.length) (W : Finset (Fin n))
    (out : ∀ z∈W,z∉Set.range f) (off : ∀ z∈W,z∉Set.range M.route.path.vertex)
    {x y : Fin n} (hx : x∈removed M W) (hy : y∈W)
    (marked : 2≤(attachments G f y).card) : G.adj x y≠true := by
  classical
  have some : ∃ s,x∈largeFlank M W s := by
    rcases Finset.mem_union.mp hx with h|h
    · exact ⟨true,h⟩
    exact ⟨false,h⟩
  obtain ⟨s,xLarge⟩ := some
  have hx : x∈flank M W s ∧ 2≤(flank M W s).card := by
    unfold largeFlank at xLarge
    split at xLarge
    · exact ⟨xLarge,by assumption⟩
    exact (Finset.notMem_empty _ xLarge).elim
  obtain ⟨z,hz,zx⟩ := Finset.exists_mem_ne (show 1<(flank M W s).card by omega) x
  obtain ⟨xW,_,xNear⟩ := flank_data M hx.1
  obtain ⟨zW,_,zNear⟩ := flank_data M hz
  have xLimit := no_multiple M long (out x xW) (off x xW) xNear
  have zLimit := no_multiple M long (out z zW) (off z zW) zNear
  have sep : y≠x := by rintro rfl;omega
  have sep' : y≠z := by rintro rfl;omega
  obtain ⟨b,by_,ne⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({endLabel s M} : Finset (Fin 7)).card < (attachments G f y).card by simp;omega)
  have distinct : b≠endLabel s M := by simpa using ne
  intro xy
  exact first_edge M long s sep sep' zx.symm (out y hy) (out x xW) (out z zW)
    (off y hy) (off x xW) (off z zW) xNear zNear distinct (attached by_) ((G.symm _ _).trans xy)

private theorem stable_big (M : Shortest G f 5) (long : 11≤M.length) (W : Finset (Fin n))
    (out : ∀ z∈W,z∉Set.range f) (off : ∀ z∈W,z∉Set.range M.route.path.vertex)
    (s : Bool) (big : 3≤(flank M W s).card) :
    ∀ x∈flank M W s,∀ y∈flank M W s,G.adj x y≠true := by
  classical
  intro x hx y hy xy
  have sep : x≠y := by rintro rfl;simp [G.loopless] at xy
  have few : ({x,y} : Finset (Fin n)).card≤2 := (Finset.card_insert_le _ _).trans (by simp)
  obtain ⟨z,hz,free⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({x,y} : Finset (Fin n)).card < (flank M W s).card by omega)
  obtain ⟨xW,xLive,xNear⟩ := flank_data M hx
  obtain ⟨yW,_,yNear⟩ := flank_data M hy
  obtain ⟨zW,_,zNear⟩ := flank_data M hz
  have xz : x≠z := fun eq=>free (by simp [eq.symm])
  have yz : y≠z := fun eq=>free (by simp [eq.symm])
  obtain ⟨a,ne,edge⟩ := opposite M long (out x xW) (off x xW) xNear xLive
  exact first_edge M long s sep xz yz (out x xW) (out y yW) (out z zW)
    (off x xW) (off y yW) (off z zW) yNear zNear ne edge xy

theorem edges_inside (M : Shortest G f 5) (long : 11≤M.length) (W : Finset (Fin n))
    (out : ∀ z∈W,z∉Set.range f) (off : ∀ z∈W,z∉Set.range M.route.path.vertex) :
    G.edgeCountIn (nearSet M W).toList≤min 2 ((nearSet M W).card/2) := by
  classical
  let L := flank M W true
  let R := flank M W false
  have size := Finset.card_union_of_disjoint (apart M long W out off)
  change (nearSet M W).card=L.card+R.card at size
  have between : directed G L R=0 := by
    unfold directed
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y hy
    obtain ⟨xW,_,xNear⟩ := flank_data M hx
    obtain ⟨yW,_,yNear⟩ := flank_data M hy
    exact ite_eq_right (opposite_no_edge M long (out x xW) (out y yW) (off x xW) (off y yW) xNear yNear)
  have all := (splitNearCore%) G L R (apart M long W out off)
  change G.edgeCountIn (nearSet M W).toList=G.edgeCountIn L.toList+G.edgeCountIn R.toList+directed G L R at all
  have group (s : Bool) :
      let S := flank M W s
      G.edgeCountIn S.toList≤1 ∧ 2*G.edgeCountIn S.toList≤S.card := by
    intro S
    by_cases large : 3≤S.card
    · have quiet := stable_big M long W out off s large
      have zero : directed G S S=0 := by
        unfold directed
        apply Finset.sum_eq_zero
        intro x hx
        apply Finset.sum_eq_zero
        intro y hy
        exact ite_eq_right (quiet x hx y hy)
      rw [diagonal] at zero
      omega
    have counts : ∀ k : Fin 3,(RamseyC9.edgePairs k.val).length≤1 ∧
        2*(RamseyC9.edgePairs k.val).length≤k.val := by decide +kernel
    have h := counts ⟨S.card,by omega⟩
    have cap := C13CliqueNineShortBudget.edges_cap G S
    change (RamseyC9.edgePairs S.card).length≤1 ∧
      2*(RamseyC9.edgePairs S.card).length≤S.card at h
    omega
  have left := group true
  have right := group false
  change G.edgeCountIn L.toList≤1 ∧ 2*G.edgeCountIn L.toList≤L.card at left
  change G.edgeCountIn R.toList≤1 ∧ 2*G.edgeCountIn R.toList≤R.card at right
  exact le_min (by omega) (by omega)

#print axioms count_removed
#print axioms removed_no_marked_contact
#print axioms edges_inside
end Erdos556External.C13CliqueSevenNearLedger
