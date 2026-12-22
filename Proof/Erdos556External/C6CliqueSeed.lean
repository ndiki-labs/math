module
import all Erdos556External.C6CliqueFanBlock
import all Erdos556External.C6InducedHull

/-! Christian Hissibini. A four-vertex clique and the full common
neighbourhood of one pair. The clique and the fan determine the support
of a maximal block seeded by a constituent on the clique. -/
namespace Erdos556External.C6CliqueSeed

open C6SquareBlocks C6MaximalBicliques C6FanEdgePaths C6IsolatedBlockEdges
open C6FanStrongInduction C6ShortCyclePaths SimpleGraph Erdos556.OddWindows
set_option autoImplicit false
universe u

def core {V : Type u} (a b c d : V) : Set V := {a,b,c,d}

structure Clique {V : Type u} (G : SimpleGraph V) (a b c d : V) : Prop where
  ab : G.Adj a b
  ac : G.Adj a c
  ad : G.Adj a d
  bc : G.Adj b c
  bd : G.Adj b d
  cd : G.Adj c d

theorem core_cases {V : Type u} {a b c d x : V} : x ∈ core a b c d ↔
    x = a ∨ x = b ∨ x = c ∨ x = d := by simp [core]

theorem core_adj {V : Type u} {G : SimpleGraph V} {a b c d : V} (h : Clique G a b c d)
    {x y : V} (hx : x ∈ core a b c d) (hy : y ∈ core a b c d) (ne : x ≠ y) : G.Adj x y := by
  rcases core_cases.1 hx with rfl | rfl | rfl | rfl <;>
    rcases core_cases.1 hy with rfl | rfl | rfl | rfl
  all_goals first
    | exact (ne rfl).elim
    | exact h.ab
    | exact h.ab.symm
    | exact h.ac
    | exact h.ac.symm
    | exact h.ad
    | exact h.ad.symm
    | exact h.bc
    | exact h.bc.symm
    | exact h.bd
    | exact h.bd.symm
    | exact h.cd
    | exact h.cd.symm

def leafSet {V : Type u} (G : SimpleGraph V) (a b c d : V) : Set V :=
  {x | G.Adj a x ∧ G.Adj b x ∧ x ∉ core a b c d}

def base {V : Type u} (a b c d : V) : SimpleGraph V where
  Adj x y := x ∈ core a b c d ∧ y ∈ core a b c d ∧ x ≠ y
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2 rfl⟩

def raw {V : Type u} (G : SimpleGraph V) (a b c d : V) : SimpleGraph V :=
  base a b c d ⊔ full G a b

theorem full_le {V : Type u} {G : SimpleGraph V} {a b : V} : full G a b ≤ G := by
  intro x y edge
  rcases full_adj.1 edge with ⟨rfl | rfl, leaf⟩ | ⟨rfl | rfl, leaf⟩
  · exact leaf.1
  · exact leaf.2
  · exact leaf.1.symm
  · exact leaf.2.symm

theorem raw_le {V : Type u} {G : SimpleGraph V} {a b c d : V} (h : Clique G a b c d) :
    raw G a b c d ≤ G :=
  sup_le (fun _ _ e => core_adj h e.1 e.2.1 e.2.2) full_le

def view {V : Type u} {G : SimpleGraph V} {a b c d : V} (h : Clique G a b c d) :
    Fans (raw G a b c d) := by
  let C := core a b c d
  let L := leafSet G a b c d
  have aCore : a ∈ C := core_cases.2 (.inl rfl)
  have bCore : b ∈ C := core_cases.2 (.inr (.inl rfl))
  have splitFull {x y : V} (edge : x = a ∨ x = b) (leaf : G.Adj a y ∧ G.Adj b y) :
      (x ∈ C ∧ y ∈ C) ∨ ∃ l : L, y = l.val ∧ (x = a ∨ x = b) := by
    by_cases inCore : y ∈ C
    · exact .inl ⟨edge.elim (fun eq => eq.symm ▸ aCore) (fun eq => eq.symm ▸ bCore),inCore⟩
    · exact .inr ⟨⟨y,leaf.1,leaf.2,inCore⟩,rfl,edge⟩
  refine ⟨C,L,Set.disjoint_left.2 (fun _ hx hy => hy.2.2 hx),a,aCore,fun _ => b,
    fun _ => bCore,fun _ => h.ab.ne',fun hx hy ne => .inl ⟨hx,hy,ne⟩,
    fun l => .inr (full_adj.2 (.inl ⟨.inl rfl,l.property.1,l.property.2.1⟩)),
    fun l => .inr (full_adj.2 (.inl ⟨.inr rfl,l.property.1,l.property.2.1⟩)),?_⟩
  intro x y edge
  rcases edge with baseEdge | fullEdge
  · exact .inl ⟨baseEdge.1,baseEdge.2.1⟩
  rcases full_adj.1 fullEdge with ⟨root,leaf⟩ | ⟨root,leaf⟩
  · exact (splitFull root leaf).imp id Or.inr
  · exact (splitFull root leaf).imp And.symm Or.inl

theorem common_support {V : Type u} {G : SimpleGraph V} {a b c d x : V}
    (ax : G.Adj a x) (bx : G.Adj b x) : x ∈ (raw G a b c d).support := by
  exact (mem_support (raw G a b c d)).2 ⟨a,.inr (full_adj.2 (.inr ⟨.inl rfl,ax,bx⟩))⟩

theorem core_support {V : Type u} {G : SimpleGraph V} {a b c d x : V}
    (h : Clique G a b c d) (hx : x ∈ core a b c d) : x ∈ (raw G a b c d).support := by
  have aCore : a ∈ core a b c d := core_cases.2 (.inl rfl)
  by_cases atA : x = a
  · exact (mem_support (raw G a b c d)).2 ⟨b,.inl ⟨hx,core_cases.2 (.inr (.inl rfl)),atA ▸ h.ab.ne⟩⟩
  · exact (mem_support (raw G a b c d)).2 ⟨a,.inl ⟨hx,aCore,atA⟩⟩

theorem no_exterior {V : Type u} {G : SimpleGraph V} (no6 : ¬ HasCycle G 6)
    {a b c d : V} (h : Clique G a b c d)
    (emptyCase : (leafSet G a b c d = ∅) → ∀ {x y z : V},
      x ∈ core a b c d → y ∈ core a b c d → x ≠ y →
      G.Adj x z → G.Adj y z → z ∈ core a b c d) :
    NoExternalSegment G (raw G a b c d) := by
  let H := view h
  apply clique_no_outside H no6 (raw_le h)
    (a := b) (b := c) (c := d)
    (core_cases.2 (.inr (.inl rfl))) (core_cases.2 (.inr (.inr (.inl rfl))))
    (core_cases.2 (.inr (.inr (.inr rfl))))
    h.ab.ne h.ac.ne h.ad.ne h.bc.ne h.bd.ne h.cd.ne
    (fun _ inside => core_cases.1 inside) (fun _ => rfl)
    (fun _ first last => common_support first last)
  intro _ _ empty _ _ _ P first last middle
  have inCore {x : V} (hx : x ∈ (raw G a b c d).support) : x ∈ core a b c d := by
    rcases C6TriangleFanBlock.support_cases H hx with hc | hl
    · exact hc
    · exact False.elim (by change x ∈ leafSet G a b c d at hl; simpa [show leafSet G a b c d = ∅ from empty] using hl)
  have endsDifferent : P.vertex 0 ≠ P.vertex 2 :=
    fun same => (by decide : (0 : Fin 3) ≠ 2) (P.injective same)
  exact middle (core_support h (emptyCase empty (inCore first) (inCore last)
    endsDifferent (P.step 0) (P.step 1).symm))

theorem contains_block {V : Type u} {G : SimpleGraph V} (no6 : ¬ HasCycle G 6)
    (family : Block G) (seed : Biclique G) (member : seed ∈ family.val)
    {a b c d : V} (h : Clique G a b c d) (within : seed.val.support ⊆ core a b c d)
    (emptyCase : (leafSet G a b c d = ∅) → ∀ {x y z : V},
      x ∈ core a b c d → y ∈ core a b c d → x ≠ y →
      G.Adj x z → G.Adj y z → z ∈ core a b c d) :
    (graph family).support ⊆ (raw G a b c d).support := by
  have seedIn : seed.val ≤ raw G a b c d :=
    fun _ _ e => .inl ⟨within e.mem_support_left,within e.symm.mem_support_left,e.ne⟩
  exact (C6InducedHull.block_support (raw_le h) (no_exterior no6 h emptyCase) family seed member seedIn).2

#check contains_block
#print axioms contains_block

end Erdos556External.C6CliqueSeed
