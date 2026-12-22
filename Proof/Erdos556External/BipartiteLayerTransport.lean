module
import all Erdos556External.LayerRoutes

/-! Private #556, Christian Hissibini.
r85 IMPAIRS-TRANSPORT-STABLES.md, "Ajout des sommets à attaches multiples";
manuscript EN, "Growing a bipartite subgraph".
Transport actual simple paths, not just their numerical lengths. Old paths
and two actual attachments per added end are explicit input requirements.
One layer raises the lower length bound by at most TWO. No growth/density
estimate or existence of the initial bipartite departure is asserted here.
-/
namespace Erdos556External.BipartiteLayerTransport

open Erdos556 LayerRoutes
universe u

def pool {V : Type u} (sides : Bool → List V) := sides false++sides true
def parity (i j : Bool) (length : Nat) : Prop := length%2=if i=j then 0 else 1
def grown {V : Type u} (sides added : Bool → List V) (i : Bool) := sides i++added i

def TwoAttachments {V : Type u} (edge : V → V → Prop) (vertices : List V) (x : V) : Prop :=
  ∃ a ∈ vertices,∃ b ∈ vertices,a ≠ b ∧ edge x a ∧ edge x b

def ExactPaths {V : Type u} (edge : V → V → Prop) (sides : Bool → List V)
    (lower upper : Nat) : Prop :=
  ∀ i j,∀ x ∈ sides i,∀ y ∈ sides j,x ≠ y → ∀ length,
    lower ≤ length → length ≤ upper → parity i j length →
    Nonempty (Route edge (pool sides) length x y)

theorem choose_attachment_avoiding {V : Type u} {edge : V → V → Prop}
    {vertices : List V} {x : V} (two : TwoAttachments edge vertices x) (avoid : V) :
    ∃ a ∈ vertices,edge x a ∧ a ≠ avoid := by
  obtain ⟨a,ha,b,hb,different,xa,xb⟩ := two
  by_cases same : a=avoid
  · exact ⟨b,hb,xb,by intro equal; exact different (same.trans equal.symm)⟩
  · exact ⟨a,ha,xa,same⟩

private theorem flip_left (i j : Bool) {length : Nat} (positive : 1 ≤ length)
    (old : parity i j length) : parity (!i) j (length-1) := by
  cases i <;> cases j <;> simp_all [parity] <;> omega

private theorem flip_right (i j : Bool) {length : Nat} (positive : 1 ≤ length)
    (old : parity i j length) : parity i (!j) (length-1) := by
  cases i <;> cases j <;> simp_all [parity] <;> omega

private theorem flip_both (i j : Bool) {length : Nat} (positive : 2 ≤ length)
    (old : parity i j length) : parity (!i) (!j) (length-2) := by
  cases i <;> cases j <;> simp_all [parity] <;> omega

theorem transport_layer {V : Type u} {edge : V → V → Prop}
    (sides added : Bool → List V) (lower upper : Nat)
    (symmetric : ∀ {x y},edge x y → edge y x)
    (oldPaths : ExactPaths edge sides lower upper)
    (outside : ∀ i,∀ x ∈ added i,x ∉ pool sides)
    (attachments : ∀ i,∀ x ∈ added i,TwoAttachments edge (sides (!i)) x) :
    ExactPaths edge (grown sides added) (lower+2) upper := by
  have oldIn : ∀ i,∀ x ∈ sides i,x ∈ pool (grown sides added) := by
    intro i x hx
    cases i
    · exact List.mem_append_left _ (List.mem_append_left _ hx)
    · exact List.mem_append_right _ (List.mem_append_left _ hx)
  have newIn : ∀ i,∀ x ∈ added i,x ∈ pool (grown sides added) := by
    intro i x hx
    cases i
    · exact List.mem_append_left _ (List.mem_append_right _ hx)
    · exact List.mem_append_right _ (List.mem_append_right _ hx)
  have oldSubset : pool sides ⊆ pool (grown sides added) := by
    intro x hx
    rcases List.mem_append.mp hx with first | second
    · exact oldIn false x first
    · exact oldIn true x second
  intro i j x hx y hy different length low high wantedParity
  rcases List.mem_append.mp hx with oldX | newX <;>
    rcases List.mem_append.mp hy with oldY | newY
  · obtain ⟨route⟩ := oldPaths i j x oldX y oldY different length (by omega) high wantedParity
    exact ⟨route.widen oldSubset⟩
  · obtain ⟨b,hb,yb,bDifferent⟩ := choose_attachment_avoiding (attachments j y newY) x
    obtain ⟨route⟩ := oldPaths i (!j) x oldX b hb bDifferent.symm (length-1)
      (by omega) (by omega) (flip_right i j (by omega) wantedParity)
    have joined := route.append y (outside j y newY) (symmetric yb)
    have inside : y::pool sides ⊆ pool (grown sides added) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | old
      · exact newIn j v newY
      · exact oldSubset old
    have result := joined.widen inside
    simpa only [show length-1+1=length by omega] using Nonempty.intro result
  · obtain ⟨a,ha,xa,aDifferent⟩ := choose_attachment_avoiding (attachments i x newX) y
    obtain ⟨route⟩ := oldPaths (!i) j a ha y oldY aDifferent (length-1)
      (by omega) (by omega) (flip_left i j (by omega) wantedParity)
    have joined := route.prepend x (outside i x newX) xa
    have inside : x::pool sides ⊆ pool (grown sides added) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | old
      · exact newIn i v newX
      · exact oldSubset old
    have result := joined.widen inside
    simpa only [show length-1+1=length by omega] using Nonempty.intro result
  · obtain ⟨a,ha,_,_,_,xa,_⟩ := attachments i x newX
    obtain ⟨b,hb,yb,bDifferent⟩ := choose_attachment_avoiding (attachments j y newY) a
    obtain ⟨route⟩ := oldPaths (!i) (!j) a ha b hb bDifferent.symm (length-2)
      (by omega) (by omega) (flip_both i j (by omega) wantedParity)
    obtain ⟨joined⟩ := attach_two_ends route x y (outside i x newX) (outside j y newY)
      different xa (symmetric yb)
    have inside : x::y::pool sides ⊆ pool (grown sides added) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | rest
      · exact newIn i v newX
      · rcases List.mem_cons.mp rest with rfl | old
        · exact newIn j v newY
        · exact oldSubset old
    have result := joined.widen inside
    simpa only [show length-2+2=length by omega] using Nonempty.intro result

#check choose_attachment_avoiding
#print axioms choose_attachment_avoiding
#check transport_layer
#print axioms transport_layer

end Erdos556External.BipartiteLayerTransport
