module
import all Erdos556External.C6CliqueSeed
import all Erdos556External.C6FiveVertexSeed
import all Erdos556External.C6TriangleSeed

/-! Christian Hissibini. Starting with a clique already in a maximal
block, recruit its full fan from the actual ambient common neighbours. -/
namespace Erdos556External.C6CliqueRecruitment

open C6CliqueSeed C6SquareBlocks C6IsolatedBlockEdges C6MaximalBicliques
open C6ShortCyclePaths SimpleGraph
set_option autoImplicit false
universe u

private theorem supported {V : Type u} {G : SimpleGraph V} {a b c d : V}
    (h : Clique G a b c d) {x : V} (hx : x ∈ (raw G a b c d).support) :
    x ∈ core a b c d ∨ x ∈ leafSet G a b c d :=
  C6TriangleFanBlock.support_cases (view h) hx

theorem avoids_core {V : Type u} {G : SimpleGraph V} {a b c d x y : V}
    (xLeaf : x ∈ leafSet G a b c d) (yCore : y ∈ core a b c d) : x ≠ y :=
  fun same => xLeaf.2.2 (same.symm ▸ yCore)

theorem leaf_chord {V : Type u} {G : SimpleGraph V} {a b c d x y : V}
    (no6 : ¬ HasCycle G 6) (h : Clique G a b c d)
    (xLeaf : x ∈ leafSet G a b c d) (yLeaf : y ∈ leafSet G a b c d)
    (edge : G.Adj x y) : False := by
  have avoid {u z : V} (hu : u ∈ leafSet G a b c d) (hz : z = a ∨ z = b ∨ z = c ∨ z = d) : u ≠ z :=
    avoids_core hu (core_cases.2 hz)
  exact no6 ((c6PathFact% Erdos556External.C6ShortCyclePaths.hex)
    edge yLeaf.1.symm h.ac h.cd h.bd.symm xLeaf.2.1
    (by simp [List.nodup_cons,edge.ne,xLeaf.1.ne',xLeaf.2.1.ne',
      avoid xLeaf (.inr (.inr (.inl rfl))),avoid xLeaf (.inr (.inr (.inr rfl))),
      yLeaf.1.ne',yLeaf.2.1.ne',avoid yLeaf (.inr (.inr (.inl rfl))),
      avoid yLeaf (.inr (.inr (.inr rfl))),h.ac.ne,h.ad.ne,h.ab.ne,h.cd.ne,h.bc.ne',h.bd.ne']))

private theorem wrong_core {V : Type u} {G : SimpleGraph V} {a b c d x y : V}
    (no6 : ¬ HasCycle G 6) (h : Clique G a b c d)
    (xLeaf : x ∈ leafSet G a b c d) (yLeaf : y ∈ leafSet G a b c d)
    (different : x ≠ y) (edge : G.Adj x c) : False := by
  have avoid {u z : V} (hu : u ∈ leafSet G a b c d) (hz : z = a ∨ z = b ∨ z = c ∨ z = d) : u ≠ z :=
    avoids_core hu (core_cases.2 hz)
  exact no6 ((c6PathFact% Erdos556External.C6ShortCyclePaths.hex)
    edge h.cd h.ad.symm yLeaf.1 yLeaf.2.1.symm xLeaf.2.1
    (by simp [List.nodup_cons,edge.ne,xLeaf.1.ne',xLeaf.2.1.ne',
      avoid xLeaf (.inr (.inr (.inr rfl))),different,h.cd.ne,h.ac.ne',h.bc.ne',
      (avoid yLeaf (.inr (.inr (.inl rfl)))).symm,h.ad.ne',h.bd.ne',
      (avoid yLeaf (.inr (.inr (.inr rfl)))).symm,yLeaf.1.ne,h.ab.ne,yLeaf.2.1.ne']))

theorem swap_tail {V : Type u} {G : SimpleGraph V} {a b c d : V} (h : Clique G a b c d) :
    Clique G a b d c :=
  ⟨h.ab,h.ad,h.ac,h.bd,h.bc,h.cd.symm⟩

theorem swap_leaf {V : Type u} {G : SimpleGraph V} {a b c d x : V}
    (hx : x ∈ leafSet G a b c d) : x ∈ leafSet G a b d c := by
  refine ⟨hx.1,hx.2.1,fun inside => hx.2.2 (core_cases.2 ?_)⟩
  exact (core_cases.1 inside).imp id (fun rest => rest.imp id Or.symm)

private theorem entry {V : Type u} {G : SimpleGraph V} {a b c d x y : V}
    (h : Clique G a b c d) (hy : y ∈ (raw G a b c d).support)
    (xAnchor : x = a ∨ x = b) (yAnchor : ¬ (y = a ∨ y = b)) : (full G a b).Adj x y := by
  apply full_adj.2
  refine .inl ⟨xAnchor,?_⟩
  rcases supported h hy with yCore | yLeaf
  · have aCore : a ∈ core a b c d := core_cases.2 (.inl rfl)
    have bCore : b ∈ core a b c d := core_cases.2 (.inr (.inl rfl))
    exact ⟨core_adj h aCore yCore (fun e => yAnchor (.inl e.symm)),
      core_adj h bCore yCore (fun e => yAnchor (.inr e.symm))⟩
  · exact ⟨yLeaf.1,yLeaf.2.1⟩

private theorem no_four_inside_three {V : Type u} (x y z w a b c : V)
    (different : [x,y,z,w].Nodup) (cover : ∀ u ∈ [x,y,z,w], u = a ∨ u = b ∨ u = c) : False := by
  classical
  have sub : [x,y,z,w].toFinset ⊆ [a,b,c].toFinset := by
    intro u hu
    simpa using cover u (List.mem_toFinset.1 hu)
  have lower := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup different] at lower
  have upper := List.toFinset_card_le [a,b,c]
  simp only [List.length_cons,List.length_nil] at lower upper
  omega

/-- Every cyclic constituent on the recruited support has an edge
crossing the two-anchor partition. -/
private theorem meets_full {V : Type u} {G : SimpleGraph V} {a b c d : V}
    (no6 : ¬ HasCycle G 6) (h : Clique G a b c d)
    (K : Biclique G) (within : K.val.support ⊆ (raw G a b c d).support) :
    ((full G a b).edgeSet ∩ K.val.edgeSet).Nonempty := by
  classical
  obtain ⟨sub,L,R,disjoint,left,right,shape⟩ := K.property.1
  obtain ⟨x,hx,z,hz,xz⟩ := left
  obtain ⟨y,hy,w,hw,yw⟩ := right
  have fromLeft {v u : V} (hv : v ∈ L) (hu : u ∈ R) : K.val.Adj v u :=
    (shape _ _).2 (.inl ⟨hv,hu⟩)
  have across {v u : V} (hv : v ∈ L) (hu : u ∈ R) : v ≠ u :=
    fun equal => (Set.disjoint_left.1 disjoint hv) (equal.symm ▸ hu)
  have xy := fromLeft hx hy
  have yz := (fromLeft hz hy).symm
  have zw := fromLeft hz hw
  have wx := (fromLeft hx hw).symm
  have xs := within xy.mem_support_left
  have ys := within yz.mem_support_left
  have zs := within zw.mem_support_left
  have ws := within wx.mem_support_left
  let P (u : V) := u = a ∨ u = b
  by_contra missing
  have sameSide {u v : V} (e : K.val.Adj u v) : P u ↔ P v := by
    constructor
    · intro pu
      by_contra nv
      exact missing ⟨s(u,v),(mem_edgeSet (full G a b)).2 (entry h (within e.symm.mem_support_left) pu nv),
        (mem_edgeSet K.val).2 e⟩
    · intro pv
      by_contra nu
      exact missing ⟨s(v,u),(mem_edgeSet (full G a b)).2 (entry h (within e.mem_support_left) pv nu),
        (mem_edgeSet K.val).2 e.symm⟩
  have nodup : [x,y,z,w].Nodup := by
    simp [List.nodup_cons,across hx hy,xz,across hx hw,(across hz hy).symm,yw,across hz hw]
  by_cases first : P x
  · have second := (sameSide xy).1 first
    have third := (sameSide yz).1 second
    have fourth := (sameSide zw).1 third
    exact no_four_inside_three x y z w a b b nodup (by
      intro u hu
      have placed : P u := by
        have each : u = x ∨ u = y ∨ u = z ∨ u = w := by simpa using hu
        rcases each with rfl | rfl | rfl | rfl
        · exact first
        · exact second
        · exact third
        · exact fourth
      exact placed.imp id Or.inl)
  have second : ¬ P y := fun py => first ((sameSide xy).2 py)
  have third : ¬ P z := fun pz => second ((sameSide yz).2 pz)
  have fourth : ¬ P w := fun pw => third ((sameSide zw).2 pw)
  have complement {u : V} (hu : u ∈ (raw G a b c d).support) (away : ¬ P u) :
      u = c ∨ u = d ∨ u ∈ leafSet G a b c d := by
    rcases supported h hu with core | leaf
    · have tail := (core_cases.1 core).resolve_left (fun equal => away (.inl equal))
      exact (tail.resolve_left (fun equal => away (.inr equal))).imp id Or.inl
    · exact .inr (.inr leaf)
  by_cases two : ∃ l r : leafSet G a b c d, l.val ≠ r.val
  · obtain ⟨l,r,different⟩ := two
    have eliminate {u v : V} (lone : u ∈ leafSet G a b c d)
        (other : v = c ∨ v = d ∨ v ∈ leafSet G a b c d) (e : G.Adj u v) : False := by
      have another : ∃ k : leafSet G a b c d, u ≠ k.val := by
        by_cases same : u = l.val
        · exact ⟨r,fun eq => different (same.symm.trans eq)⟩
        · exact ⟨l,same⟩
      obtain ⟨k,uk⟩ := another
      rcases other with rfl | rfl | leaf
      · exact wrong_core no6 h lone k.property uk e
      · exact wrong_core no6 (swap_tail h) (swap_leaf lone) (swap_leaf k.property) uk e
      · exact leaf_chord no6 h lone leaf e
    have justCore {u v : V} (hu : u ∈ (raw G a b c d).support) (hv : v ∈ (raw G a b c d).support)
        (uAway : ¬ P u) (vAway : ¬ P v) (e : K.val.Adj u v) : u = c ∨ u = d := by
      rcases complement hu uAway with hc | hd | leaf
      · exact .inl hc
      · exact .inr hd
      · exact (eliminate leaf (complement hv vAway) (sub e)).elim
    exact no_four_inside_three x y z w c d d nodup (by
      intro u hu
      have each : u = x ∨ u = y ∨ u = z ∨ u = w := by simpa using hu
      rcases each with rfl | rfl | rfl | rfl
      · exact (justCore xs ys first second xy).imp id Or.inl
      · exact (justCore ys zs second third yz).imp id Or.inl
      · exact (justCore zs ws third fourth zw).imp id Or.inl
      · exact (justCore ws xs fourth first wx).imp id Or.inl)
  let v := if present : (leafSet G a b c d).Nonempty then present.choose else c
  have leafValue {u : V} (hu : u ∈ leafSet G a b c d) : u = v := by
    have present : (leafSet G a b c d).Nonempty := ⟨u,hu⟩
    have h : u = present.choose := by
      by_contra ne
      exact two ⟨⟨u,hu⟩,⟨present.choose,present.choose_spec⟩,ne⟩
    simpa [v,present] using h
  exact no_four_inside_three x y z w c d v nodup (by
    intro u hu
    have each : u = x ∨ u = y ∨ u = z ∨ u = w := by simpa using hu
    rcases each with rfl | rfl | rfl | rfl
    · exact (complement xs first).imp id (fun r => r.imp id leafValue)
    · exact (complement ys second).imp id (fun r => r.imp id leafValue)
    · exact (complement zs third).imp id (fun r => r.imp id leafValue)
    · exact (complement ws fourth).imp id (fun r => r.imp id leafValue))

private theorem full_is_cyclic {V : Type u} {G : SimpleGraph V} {a b c d : V}
    (h : Clique G a b c d) : CyclicBiclique G (full G a b) := by
  let L : Set V := {a,b}
  let R : Set V := {t | G.Adj a t ∧ G.Adj b t}
  have disjoint : Disjoint L R := by
    apply Set.disjoint_left.2
    intro x hx hr
    have placed : x = a ∨ x = b := by simpa [L] using hx
    exact placed.elim hr.1.ne' hr.2.ne'
  refine ⟨full_le,L,R,disjoint,⟨a,by simp [L],b,by simp [L],h.ab.ne⟩,
    ⟨c,⟨h.ac,h.bc⟩,d,⟨h.ad,h.bd⟩,h.cd.ne⟩,?_⟩
  intro x y
  rw [full_adj]
  rfl

/-- The full biclique of the recruited fan is absorbed into the block. -/
theorem recruit {V : Type u} [Finite V] {G : SimpleGraph V} (no6 : ¬ HasCycle G 6)
    (family : Block G) {a b c d : V} (h : Clique G a b c d)
    (within : (graph family).support ⊆ (raw G a b c d).support) : full G a b ≤ graph family := by
  classical
  let pool : Set (SimpleGraph V) := {K | CyclicBiclique G K}
  obtain ⟨K,contain,maximal⟩ := pool.toFinite.exists_le_maximal (show full G a b ∈ pool from full_is_cyclic h)
  let j : Biclique G := ⟨K,maximal⟩
  have member : j ∈ family.val := C6BlockMaximality.mem_of_touches family j (fun i hi => by
    have supported : i.val.support ⊆ (raw G a b c d).support := by
      intro x hx
      obtain ⟨y,e⟩ := (mem_support i.val).1 hx
      exact within (iSup_adj.2 ⟨⟨i,hi⟩,e⟩ : (graph family).Adj x y).mem_support_left
    obtain ⟨e,fan,other⟩ := meets_full no6 h i supported
    exact ⟨e,edgeSet_mono contain fan,other⟩)
  exact contain.trans (le_iSup (fun i : family.val => i.val.val) ⟨j,member⟩)

#check recruit
#print axioms recruit

end Erdos556External.C6CliqueRecruitment
