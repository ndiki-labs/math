module
public meta import Lean.PrivateName
import all C7RimTwelveBipartiteTables

/-! In a bipartite twelve-rim with at least twenty-eight edges, two
outside contacts in opposite parity classes close a seven-cycle. -/
namespace Erdos556External.C7RimTwelveBipartite

open RamseyC9 ExteriorBlockReduction C7HamiltonianCatalogue C7RimTwelveBasic C7RimTwelveBipartiteTables
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def ParityCut (H : Graph 12) : Prop := ∀ x y,H.Adj x y → Opposite (x,y)

theorem parity_cut {H : Graph 12} (proper : H.Bipartite)
    (edges : ∀ i,H.Adj i (cycleStep i 1)) : ParityCut H := by
  obtain ⟨p,good⟩ := proper
  have flip (i : Fin 12) : p (cycleStep i 1)= !(p i) := by
    have ne := good i (cycleStep i 1) (edges i)
    generalize p i=z at *
    generalize p (cycleStep i 1)=y at *
    cases z <;> cases y <;> simp_all
  have keyed : ∀ (j : Nat) (fit : j<12),
      p ⟨j,fit⟩=if j%2=0 then p 0 else !(p 0) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp
    | succ j ih =>
      intro fit
      let i : Fin 12 := ⟨j,by omega⟩
      have exact : cycleStep i 1=⟨j+1,fit⟩ := Fin.ext (Nat.mod_eq_of_lt fit)
      have march := flip i
      rw [exact,ih] at march
      by_cases h : j%2=0
      · have next : (j+1)%2≠0 := by omega
        simpa [h,next] using march
      have next : (j+1)%2=0 := by omega
      simpa [h,next] using march
  intro x y e
  have ne := good x y e
  have sameX := keyed x.val x.isLt
  have sameY := keyed y.val y.isLt
  change p x=_ at sameX
  change p y=_ at sameY
  intro same
  rw [sameX,sameY,show x.val%2=y.val%2 from same] at ne
  exact ne rfl

private def cut : Finset (Edge 12) := (edgePairs 12).toFinset.filter Opposite

private theorem cut_card : cut.card=36 := by decide +kernel

private noncomputable def missing_edges (H : Graph 12) : Finset (Edge 12) := by
  classical
  exact cut.filter fun e=>¬EdgePresent H e

private theorem deficit (H : Graph 12) (cross : ParityCut H) :
    (missing_edges H).card+H.edgeCount=36 := by
  classical
  let L := (edgePairs 12).filter (fun p=>decide (EdgePresent H p))
  have noDup : L.Nodup := List.filter_sublist.nodup (by decide +kernel)
  have count : H.edgeCount=L.toFinset.card := by
    unfold Graph.edgeCount
    rw [List.countP_eq_length_filter,List.toFinset_card_of_nodup noDup]
    rfl
  have eq : L.toFinset=cut.filter (EdgePresent H) := by
    ext e
    simp only [L,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,Finset.mem_filter,cut]
    constructor
    · rintro ⟨h,eH⟩
      exact ⟨⟨h,cross e.1 e.2 eH⟩,eH⟩
    exact fun ⟨⟨h,_⟩,eH⟩=>⟨h,eH⟩
  rw [count,eq,Nat.add_comm]
  exact (Finset.card_filter_add_card_filter_not (EdgePresent H)).trans cut_card

private theorem near_conflict (G : Graph 13) (cross : ParityCut (core G))
    (ham : ∀ i,(core G).Adj i (cycleStep i 1)) (many : 28≤(core G).edgeCount)
    (avoid : ¬ContainsExact G 7) (m : Fin 2)
    (head : (0 : Fin 12)∈contacts G) (last : finish m∈contacts G) : False := by
  classical
  have missing (i : Fin 9) : ∃ e∈extra m i,¬EdgePresent (core G) e := by
    by_contra! all
    apply avoid (realise G (complete m i) ?_)
    intro e he
    have opening : EdgePresent G (outer 0) := (Finset.mem_filter.mp head).2
    have closing : EdgePresent G (outer (finish m)) := (Finset.mem_filter.mp last).2
    rcases List.mem_append.mp he with base|rest
    · simp only [List.mem_cons] at base
      rcases base with rfl|rfl|hr
      · exact opening
      · exact closing
      exact rim_edges G ham e hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp rest
    exact all q hq
  choose f selected miss using missing
  let D := missing_edges (core G)
  have inside (i : Fin 9) : f i∈D := by
    obtain ⟨h,o⟩ := allowed m i (f i) (selected i)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h,o⟩,miss i⟩
  let embed (i : Fin 9) : ↥D := ⟨f i,inside i⟩
  have inj : Function.Injective embed := by
    intro i j h
    have eq := congrArg Subtype.val h
    change f i=f j at eq
    exact disjoint m i j (f i) (selected i) (eq.symm ▸ selected j)
  have paid := Fintype.card_le_of_injective embed inj
  rw [Fintype.card_fin,Fintype.card_coe] at paid
  have formula : D.card+(core G).edgeCount=36 := deficit _ cross
  omega

private theorem orientation : ∀ a b : Fin 12,a.val%2≠b.val%2 →
    ∃ x : Fin 12,∃ d∈([1,3,5] : List (Fin 12)),
    (a=x ∧ b=cycleStep x d.val) ∨ (b=x ∧ a=cycleStep x d.val) := by decide +kernel

macro "smallRimFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C7HamiltonianSmall name.getId))

theorem both_sides (G : Graph 13) (cross : ParityCut (core G))
    (ham : ∀ i,(core G).Adj i (cycleStep i 1)) (many : 28≤(core G).edgeCount)
    (avoid : ¬ContainsExact G 7) {a b : Fin 12} (ha : a∈contacts G) (hb : b∈contacts G)
    (different : a.val%2≠b.val%2) : False := by
  classical
  have ⟨x,d,hd,orient⟩ := orientation a b different
  have known : x∈contacts G ∧ cycleStep x d.val∈contacts G := by
    rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨ha,hb⟩
    exact ⟨hb,ha⟩
  let H := G.induced (rotate x)
  have new_ham (i : Fin 12) : (core H).Adj i (cycleStep i 1) := by
    change G.Adj (rotate x i.castSucc) (rotate x (cycleStep i 1).castSucc)
    rw [rotate_from,rotate_rim]
    exact ham (cycleStep x i.val)
  have new_none : ¬ContainsExact H 7 :=
    fun h=>avoid (exact_cycle_of_induced G (rotate x) (rotate_inj x) h)
  have new_cross (i j : Fin 12) (edge : (core H).Adj i j) : Opposite (i,j) := by
    have parity : ∀ (r u v : Fin 12),u.val%2=v.val%2→
        (cycleStep r u.val).val%2=(cycleStep r v.val).val%2 := by decide +kernel
    intro same
    change G.Adj (rotate x i.castSucc) (rotate x j.castSucc) at edge
    rw [rotate_from,rotate_from] at edge
    exact cross _ _ edge (parity x i j same)
  have inner_count : (core H).edgeCount=(core G).edgeCount := by
    let g (i : Fin 12) := cycleStep x i.val
    have inj : Function.Injective g := by
      intro a b h
      apply Fin.castSucc_injective _
      apply rotate_inj x
      rw [rotate_from,rotate_from]
      exact congrArg Fin.castSucc h
    have eq : core H=(core G).induced g := by
      change G.induced (fun i : Fin 12=>rotate x i.castSucc)=
        G.induced (fun i : Fin 12=>(g i).castSucc)
      rw [show (fun i : Fin 12=>rotate x i.castSucc)=(fun i : Fin 12=>(g i).castSucc) from
        funext (rotate_from x)]
    rw [eq]
    exact (smallRimFact% Erdos556External.C7HamiltonianSmall.edges_preserved) (core G) g inj
  have first : (0 : Fin 12)∈contacts H := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change G.Adj (rotate x (0 : Fin 12).castSucc) (Fin.last 12)
    rw [rotate_from]
    change G.Adj (cycleStep x 0).castSucc (Fin.last 12)
    rw [show cycleStep x 0=x from (by decide +kernel : ∀ x : Fin 12,cycleStep x 0=x) x]
    exact (Finset.mem_filter.mp known.1).2
  have second : d∈contacts H := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change G.Adj (rotate x d.castSucc) (Fin.last 12)
    rw [rotate_from]
    exact (Finset.mem_filter.mp known.2).2
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
  rcases hd with rfl|rfl|rfl
  · exact near_conflict H new_cross new_ham (by omega) new_none 0 first second
  · exact near_conflict H new_cross new_ham (by omega) new_none 1 first second
  apply new_none (realise H direct ?_)
  intro e he
  simp only [List.mem_cons] at he
  rcases he with rfl|rfl|hh
  · exact (Finset.mem_filter.mp first).2
  · exact (Finset.mem_filter.mp second).2
  exact rim_edges H new_ham e hh

#print axioms both_sides
end Erdos556External.C7RimTwelveBipartite
