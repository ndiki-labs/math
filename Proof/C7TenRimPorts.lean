module
import all C7ThirteenNineRim

/-! Exact short paths in a dense bipartite ten-rim. Each family of
labelled routes charges different unavailable cross-edges. -/
namespace Erdos556External.C7TenRimPorts

open RamseyC9 C7HamiltonianCatalogue
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def OppositeShore (e : Edge 10) : Prop := e.1.val % 2 ≠ e.2.val % 2
instance (e : Edge 10) : Decidable (OppositeShore e) := by unfold OppositeShore; infer_instance

def ParityCut (H : Graph 10) : Prop := ∀ x y,H.Adj x y → OppositeShore (x,y)

theorem parity_cut {H : Graph 10} (proper : H.Bipartite)
    (edges : ∀ i,H.Adj i (cycleStep i 1)) : ParityCut H := by
  obtain ⟨p,good⟩ := proper
  have flip (i : Fin 10) : p (cycleStep i 1)= !(p i) := by
    have ne := good i (cycleStep i 1) (edges i)
    generalize p i=z at *
    generalize p (cycleStep i 1)=y at *
    cases z <;> cases y <;> simp_all
  have keyed : ∀ (j : Nat) (fit : j<10),
      p ⟨j,fit⟩=if j%2=0 then p 0 else !(p 0) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp
    | succ j ih =>
      intro fit
      let i : Fin 10 := ⟨j,by omega⟩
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

private def cut : Finset (Edge 10) := (edgePairs 10).toFinset.filter OppositeShore

private theorem cut_card : cut.card=25 := by decide +kernel

private noncomputable def missing_edges (H : Graph 10) : Finset (Edge 10) := by
  classical
  exact cut.filter fun e=>¬EdgePresent H e

private theorem deficit (H : Graph 10) (cross : ParityCut H) :
    (missing_edges H).card+H.edgeCount=25 := by
  classical
  let L := (edgePairs 10).filter (fun p=>decide (EdgePresent H p))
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

private def routes (k : Nat) (d : Fin 10) : List (Word 10) :=
  match k,d.val with
  | 3, 1 => [[0, 9, 8, 1],
      [0, 3, 2, 1],
      [0, 9, 2, 1],
      [0, 9, 4, 1],
      [0, 9, 6, 1],
      [0, 5, 2, 1],
      [0, 7, 2, 1]]
  | 3, 3 => [[0, 1, 2, 3]]
  | 3, 5 => [[0, 9, 6, 5],
      [0, 1, 6, 5],
      [0, 7, 6, 5],
      [0, 1, 4, 5],
      [0, 3, 4, 5],
      [0, 9, 4, 5],
      [0, 9, 8, 5],
      [0, 1, 2, 5]]
  | 4, 2 => [[0, 9, 4, 3, 2],
      [0, 1, 4, 3, 2],
      [0, 9, 8, 3, 2],
      [0, 5, 4, 3, 2],
      [0, 9, 8, 1, 2],
      [0, 9, 8, 7, 2],
      [0, 7, 4, 3, 2],
      [0, 9, 6, 5, 2],
      [0, 1, 6, 3, 2]]
  | 4, 4 => [[0, 1, 2, 3, 4]]
  | 5, 1 => [[0, 9, 4, 3, 2, 1],
      [0, 9, 8, 7, 6, 1],
      [0, 9, 8, 7, 2, 1],
      [0, 9, 8, 3, 2, 1],
      [0, 5, 4, 3, 2, 1],
      [0, 7, 6, 3, 2, 1],
      [0, 9, 8, 7, 4, 1],
      [0, 3, 4, 5, 2, 1],
      [0, 9, 6, 7, 8, 1]]
  | 5, 3 => [[0, 9, 8, 7, 6, 3],
      [0, 1, 6, 5, 4, 3],
      [0, 9, 8, 7, 4, 3],
      [0, 1, 2, 5, 4, 3],
      [0, 9, 8, 7, 2, 3],
      [0, 9, 8, 1, 2, 3],
      [0, 7, 6, 5, 4, 3],
      [0, 9, 6, 5, 4, 3],
      [0, 9, 8, 5, 4, 3],
      [0, 9, 2, 1, 4, 3],
      [0, 5, 6, 7, 8, 3]]
  | 5, 5 => [[0, 1, 2, 3, 4, 5]]
  | _,_ => []

private def label (k : Nat) (L : Word 10) (i : Fin (k+1)) : Fin 10 := L.getD i.val 0

private def edge (k : Nat) (L : Word 10) (i : Fin k) : Edge 10 :=
  canon (label k L i.castSucc) (label k L i.succ)

private def extra (k : Nat) (L : Word 10) : List (Edge 10) :=
  ((List.finRange k).map (edge k L)).filter (fun e=>e∉(rim : List (Edge 10)))

private def Good (k : Nat) (d : Fin 10) (L : Word 10) : Prop :=
  (label k L 0=0) ∧ (label k L (Fin.last k)=d) ∧ Function.Injective (label k L) ∧
    ∀ e∈extra k L,e∈edgePairs 10 ∧ OppositeShore e

private instance (k : Nat) (d : Fin 10) (L : Word 10) : Decidable (Good k d L) := by
  unfold Good Function.Injective
  infer_instance

private def apart (k : Nat) (X Y : Word 10) : Prop :=
  ∀ e∈extra k X,e∉extra k Y

private instance (k : Nat) (X Y : Word 10) : Decidable (apart k X Y) := by
  unfold apart
  infer_instance

private def Valid (k : Nat) (d : Fin 10) (stock : Nat) : Prop :=
  (∀ L∈routes k d, Good k d L) ∧
    ((routes k d).Pairwise (apart k)) ∧
    ((∃ L∈routes k d,extra k L=[]) ∨ 25-stock<(routes k d).length)

private instance (k : Nat) (d : Fin 10) (stock : Nat) : Decidable (Valid k d stock) := by
  unfold Valid
  infer_instance

private theorem valid :
    Valid 3 1 19 ∧ Valid 3 3 18 ∧ Valid 3 5 18 ∧
    Valid 4 2 18 ∧ Valid 4 4 18 ∧
    Valid 5 1 18 ∧ Valid 5 3 18 ∧ Valid 5 5 18 := by decide +kernel

private theorem canonical_link (H : Graph 10) {x y : Fin 10}
    (h : EdgePresent H (canon x y)) : H.Adj x y := by
  unfold canon EdgePresent at h
  split at h
  · exact h
  exact H.symmetric h

private theorem rooted (H : Graph 10) (cross : ParityCut H)
    (ham : ∀ i,H.Adj i (cycleStep i 1)) {k d stock} (many : stock≤H.edgeCount)
    (checks : Valid k d stock) : Nonempty (H.SimplePath k 0 d) := by
  classical
  obtain ⟨catalogue,disjoint,bound⟩ := checks
  have realize (L : Word 10) (mem : L∈routes k d)
      (supplied : ∀ e∈extra k L,EdgePresent H e) : Nonempty (H.SimplePath k 0 d) := by
    obtain ⟨first,last,unique,_⟩ := catalogue L mem
    refine ⟨⟨label k L,unique,first,last,?_⟩⟩
    intro i
    apply canonical_link
    by_cases along : edge k L i∈(rim : List (Edge 10))
    · exact rim_present H ham _ along
    apply supplied
    exact List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,decide_eq_true along⟩
  rcases bound with ⟨L,mem,clear⟩|bound
  · exact realize L mem (by rw [clear];simp)
  by_contra absent
  have missing (i : Fin (routes k d).length) :
      ∃ e∈extra k ((routes k d)[i.val]),¬EdgePresent H e := by
    have mem : (routes k d)[i.val]∈routes k d := List.getElem_mem _
    by_contra! all
    exact absent (realize _ mem all)
  choose f seen missing using missing
  let D := missing_edges H
  have into (i : Fin (routes k d).length) : f i∈D := by
    have includes := (catalogue _ (List.getElem_mem i.isLt)).2.2.2 _ (seen i)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr includes.1,includes.2⟩,missing i⟩
  let pick (i : Fin (routes k d).length) : D := ⟨f i,into i⟩
  have unique : Function.Injective pick := by
    intro i j same
    have eq : f i=f j := congrArg Subtype.val same
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with earlier|sameIndex|later
    · exact ((List.pairwise_iff_getElem.mp disjoint i.val j.val i.isLt j.isLt earlier)
        _ (seen i) (eq.symm ▸ seen j)).elim
    · exact sameIndex
    exact ((List.pairwise_iff_getElem.mp disjoint j.val i.val j.isLt i.isLt later)
      _ (seen j) (eq ▸ seen i)).elim
  have owed := Fintype.card_le_of_injective pick unique
  rw [Fintype.card_fin,Fintype.card_coe] at owed
  have equation : D.card+H.edgeCount=25 := deficit H cross
  omega

private theorem rotate_injective : ∀ a : Fin 10, Function.Injective (fun i : Fin 10=>cycleStep a i.val) :=
  by decide +kernel

private theorem rotate_parity : ∀ a i j : Fin 10,i.val%2=j.val%2 →
    (cycleStep a i.val).val%2=(cycleStep a j.val).val%2 := by decide +kernel

private theorem move (H : Graph 10) (cross : ParityCut H)
    (ham : ∀ i,H.Adj i (cycleStep i 1)) {k d stock} (many : stock≤H.edgeCount)
    (checks : Valid k d stock) (a : Fin 10) : Nonempty (H.SimplePath k a (cycleStep a d.val)) := by
  let f (i : Fin 10) := cycleStep a i.val
  let J := H.induced f
  have same := (smallRimFact% Erdos556External.C7HamiltonianSmall.edges_preserved) H f (rotate_injective a)
  obtain ⟨P⟩ := rooted J (fun i j h parity=>cross _ _ h (rotate_parity a i j parity))
    (fun i=>by
      change H.Adj (cycleStep a i.val) (cycleStep a (cycleStep i 1).val)
      rw [show ∀ a i : Fin 10,cycleStep a (cycleStep i 1).val=cycleStep (cycleStep a i.val) 1 from by decide +kernel]
      exact ham _) (same.symm ▸ many) checks
  refine ⟨⟨f∘P.vertex,(rotate_injective a).comp P.injective,?_,?_,P.consecutive⟩⟩
  · change cycleStep a (P.vertex 0).val=a
    have h : P.vertex 0=(0 : Fin 10) := P.first
    rw [h]
    exact (by decide +kernel : ∀ a : Fin 10,cycleStep a 0=a) a
  change cycleStep a (P.vertex (Fin.last k)).val=cycleStep a d.val
  rw [P.last]

theorem five (H : Graph 10) (cross : ParityCut H) (ham : ∀ i,H.Adj i (cycleStep i 1))
    (dense : 18≤H.edgeCount) (a : Fin 10) :
    Nonempty (H.SimplePath 5 a (cycleStep a 1)) ∧
      Nonempty (H.SimplePath 5 a (cycleStep a 3)) ∧ Nonempty (H.SimplePath 5 a (cycleStep a 5)) :=
  ⟨move H cross ham dense valid.2.2.2.2.2.1 a,
    move H cross ham dense valid.2.2.2.2.2.2.1 a,
    move H cross ham dense valid.2.2.2.2.2.2.2 a⟩

theorem four (H : Graph 10) (cross : ParityCut H) (ham : ∀ i,H.Adj i (cycleStep i 1))
    (dense : 18≤H.edgeCount) (a : Fin 10) :
    Nonempty (H.SimplePath 4 a (cycleStep a 2)) ∧ Nonempty (H.SimplePath 4 a (cycleStep a 4)) :=
  ⟨move H cross ham dense valid.2.2.2.1 a,move H cross ham dense valid.2.2.2.2.1 a⟩

theorem three_at_19 (H : Graph 10) (cross : ParityCut H) (ham : ∀ i,H.Adj i (cycleStep i 1))
    (dense : 19≤H.edgeCount) (a : Fin 10) : Nonempty (H.SimplePath 3 a (cycleStep a 1)) :=
  move H cross ham dense valid.1 a

theorem three (H : Graph 10) (cross : ParityCut H) (ham : ∀ i,H.Adj i (cycleStep i 1))
    (dense : 18≤H.edgeCount) (a : Fin 10) :
    Nonempty (H.SimplePath 3 a (cycleStep a 3)) ∧ Nonempty (H.SimplePath 3 a (cycleStep a 5)) :=
  ⟨move H cross ham dense valid.2.1 a,move H cross ham dense valid.2.2.1 a⟩

#print axioms five
#print axioms four
#print axioms three_at_19
#print axioms three
end Erdos556External.C7TenRimPorts
