module
public meta import Lean.PrivateName
import all C13Order49JointRimContacts
import all C13ColourOrder49OneHeptagonFrontier

/-! Transport the exact joint cut bound and the vertices free of
retained-shore contacts along the actual two-rim deletion chain. -/
namespace Erdos556External.C13Order49HeptagonJointLedger

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C13TerminalChain C13TerminalCutNumbers C13BipartiteDefects
open C13BipartiteBlock (StableCap)
open C13Order49JointShoreRoutes (Same)
open C13Order49JointRimContacts (fee)
open C13OddRimOppositeContacts (Opposite)
open C12ShortCircumference (relation)
open C13PentagonPartitionBudget (image)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "oldDoubledRimSize%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13WideSuffixBudget
    `Erdos556External.C13WideSuffixBudget.doubled))

theorem account {n m : Nat} {G : Graph n} {label : Fin m ↪ Fin n} {lengths : List Nat}
    (chain : Chain G m label lengths) (U V : Finset (Fin m)) (apart : Disjoint U V)
    (avoid : ¬G.ContainsCycle 13) (small : ∀ k∈lengths,k≤9)
    (left : Same (relation (G.induced label label.injective)) U)
    (right : Same (relation (G.induced label label.injective)) V)
    (opposite : Opposite (relation (G.induced label label.injective)) U V) :
    G.edgeCount≤(G.induced label label.injective).edgeCount+
      lengths.sum+crossCycles lengths+lengths.length*fee m U.card V.card := by
  induction chain with
  | @stop n G =>
    let identity := Function.Embedding.refl (Fin n)
    have same : (List.finRange n).map identity=List.finRange n := List.map_id _
    have counts := G.edgeCountIn_induced identity identity.injective (List.finRange n)
    rw [same,Graph.edgeCountIn_finRange,Graph.edgeCountIn_finRange] at counts
    simp only [List.sum_nil,crossCycles,List.length_nil,Nat.zero_mul,Nat.add_zero]
    exact counts.symm.le
  | @cut n k m G r E label lengths odd large shorter edges rest ih =>
    have tailSmall (h : Nat) (hh : h∈lengths) := small h (List.mem_cons_of_mem k hh)
    have previous := ih U V apart (C13TerminalRemoval.lift_avoid E avoid) tailSmall left right opposite
    have across := C13Order49JointRimContacts.cut_charge E label U V apart odd large
      (small k List.mem_cons_self) shorter avoid left right opposite
    have restSize := C13TerminalCharges.Chain.size rest
    have sumSize : n-k-m=lengths.sum := by omega
    change G.edgeCount≤(E.graph.induced label label.injective).edgeCount+
      (k::lengths).sum+crossCycles (k::lengths)+(k::lengths).length*fee m U.card V.card
    rw [sumSize] at across
    simp only [List.sum_cons,crossCycles,oldDoubledRimSize%,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem reserve {n m : Nat} {G : Graph n} {L : Fin m ↪ Fin n} {lengths : List Nat}
    (chain : Chain G m L lengths) (U : Finset (Fin m)) (avoid : ¬G.ContainsCycle 13)
    (small : ∀ k∈lengths,k≤9) (paths : Same (relation (G.induced L L.injective)) U) :
    ∃ S : Finset (Fin n), (lengths.map (·-2)).sum≤S.card ∧
      Disjoint S (image L) ∧ ∀ v∈S,∀ x∈U,¬(relation G).Adj v (L x) := by
  classical
  induction chain with
  | stop => exact ⟨∅,by simp,Finset.disjoint_empty_left _,fun _ hv=>False.elim (Finset.notMem_empty _ hv)⟩
  | @cut n k m G r E L lengths odd large short edges tail ih =>
    have smallTail (h : Nat) (mem : h∈lengths) := small h (List.mem_cons_of_mem k mem)
    obtain ⟨R,rSize,rDis,rFree⟩ := ih U (C13TerminalRemoval.lift_avoid E avoid) smallTail paths
    obtain ⟨Q,qSize,qFree⟩ := C13Order49JointRimContacts.free_vertices E L U odd large
      (small k List.mem_cons_self) short avoid paths
    let A := Q.map r.vertices
    let B := R.map E.label
    have ADis : Disjoint A B := Finset.disjoint_left.mpr (by
      intro _ ha hb
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨j,_,same⟩ := Finset.mem_map.mp hb
      exact E.fresh j i same.symm)
    have stock := Finset.card_union_of_disjoint ADis
    change (A∪B).card=(Q.map r.vertices).card+(R.map E.label).card at stock
    rw [Finset.card_map,Finset.card_map] at stock
    refine ⟨A∪B,?_,?_,?_⟩
    · simp only [List.map_cons,List.sum_cons]
      omega
    · apply Finset.disjoint_left.mpr
      intro v hv hit
      obtain ⟨x,_,eq⟩ := Finset.mem_map.mp hit
      rcases Finset.mem_union.mp hv with left|right
      · obtain ⟨i,_,same⟩ := Finset.mem_map.mp left
        exact E.fresh (L x) i (same.trans eq.symm)
      obtain ⟨j,jR,same⟩ := Finset.mem_map.mp right
      have liftEq : j=L x := E.label.injective (same.trans eq.symm)
      exact Finset.disjoint_left.mp rDis jR (Finset.mem_map.mpr ⟨x,Finset.mem_univ _,liftEq.symm⟩)
    intro v hv x hx edge
    rcases Finset.mem_union.mp hv with left|right
    · obtain ⟨i,iq,rfl⟩ := Finset.mem_map.mp left
      exact qFree i iq x hx edge
    obtain ⟨j,jR,rfl⟩ := Finset.mem_map.mp right
    exact rFree j jR x hx edge

private theorem stable_three {n : Nat} (G : Graph n) (short : MissingShorterOdd G 5)
    (S : Finset (Fin n)) (six : 6≤S.card) :
    ∃ T⊆S,T.card=3 ∧ ∀ u∈T,∀ v∈T,¬(relation G).Adj u v := by
  classical
  have free := C13OddRimBudget.triangle_free_of_no_three G (short 3 (by decide) (by decide))
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0<S.card)
  let A := S.filter (fun z=>(relation G).Adj x z)
  let B := (S.erase x)\A
  have aSub : A⊆S.erase x := by
    intro y hy
    obtain ⟨yS,near⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_erase.mpr ⟨fun eq=>(relation G).loopless x (eq ▸ near),yS⟩
  have all := Finset.card_sdiff_of_subset aSub
  rw [Finset.card_erase_of_mem hx] at all
  by_cases enough : 3≤A.card
  · obtain ⟨T,subset,size⟩ := Finset.exists_subset_card_eq enough
    refine ⟨T,subset.trans (Finset.filter_subset _ _),size,?_⟩
    intro u hu v hv uv
    have xu := (Finset.mem_filter.mp (subset hu)).2
    have xv := (Finset.mem_filter.mp (subset hv)).2
    exact Bool.false_ne_true ((free _ _ _ xu uv).symm.trans ((relation G).symmetric xv))
  have bSize : 3≤B.card := by change B.card=_ at all;omega
  obtain ⟨W,wSub,wSize⟩ := Finset.exists_subset_card_eq bSize
  have bApart (v : Fin n) (hv : v∈B) : v≠x ∧ v∈S ∧ ¬(relation G).Adj x v := by
    obtain ⟨vr,away⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨ne,atS⟩ := Finset.mem_erase.mp vr
    exact ⟨ne,atS,fun edge=>away (Finset.mem_filter.mpr ⟨atS,edge⟩)⟩
  have choice : ∃ u∈W,∃ v∈W,u≠v ∧ ¬(relation G).Adj u v := by
    by_contra! clique
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (by omega : 0<W.card)
    have afterU : (W.erase u).card=2 := by rw [Finset.card_erase_of_mem hu,wSize]
    obtain ⟨v,w,setApart,listed⟩ := Finset.card_eq_two.mp afterU
    have vHere : v∈W.erase u := by rw [listed];simp
    have wHere : w∈W.erase u := by rw [listed];simp
    obtain ⟨vu,hv⟩ := Finset.mem_erase.mp vHere
    obtain ⟨wu,hw⟩ := Finset.mem_erase.mp wHere
    have uv := clique u hu v hv vu.symm
    have vw := clique v hv w hw setApart
    have uw := clique u hu w hw wu.symm
    exact Bool.false_ne_true ((free _ _ _ uv vw).symm.trans ((relation G).symmetric uw))
  obtain ⟨u,hu,v,hv,uv,noUV⟩ := choice
  obtain ⟨ux,uS,noXU⟩ := bApart u (wSub hu)
  obtain ⟨vx,vS,noXV⟩ := bApart v (wSub hv)
  let T : Finset (Fin n) := {x,u,v}
  refine ⟨T,?_,?_,?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact hx
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact uS
    exact (Finset.mem_singleton.mp hz).symm ▸ vS
  · change ({x,u,v} : Finset (Fin n)).card=3
    rw [Finset.card_insert_of_notMem (by simp [ux.symm,vx.symm]),
      Finset.card_insert_of_notMem (by simp [uv]),Finset.card_singleton]
  intro a ha b hb
  change a∈({x,u,v} : Finset (Fin n)) at ha
  change b∈({x,u,v} : Finset (Fin n)) at hb
  have noUX : ¬(relation G).Adj u x := fun hit=>noXU ((relation G).symmetric hit)
  have noVX : ¬(relation G).Adj v x := fun hit=>noXV ((relation G).symmetric hit)
  have noVU : ¬(relation G).Adj v u := fun hit=>noUV ((relation G).symmetric hit)
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    first | exact (relation G).loopless _ | assumption

theorem stable_bound {n m : Nat} {G : Graph n} {L : Fin m ↪ Fin n}
    (chain : Chain G m L [5,7]) (U : Finset (Fin m))
    (stable : StableCap (relation G) 20) (short : MissingShorterOdd G 5)
    (avoid : ¬G.ContainsCycle 13) (paths : Same (relation (G.induced L L.injective)) U)
    (independent : ∀ x∈U,∀ y∈U,¬(relation (G.induced L L.injective)).Adj x y) : U.card≤17 := by
  classical
  obtain ⟨S,stock,disjoint,free⟩ := reserve chain U avoid (by simp) paths
  have six : 6≤S.card := by change 8≤S.card at stock;omega
  obtain ⟨T,sub,size,tIndependent⟩ := stable_three G short S six
  let W := U.map L
  have apart : Disjoint T W := disjoint.mono sub (Finset.map_subset_map.mpr (Finset.subset_univ U))
  have wIndependent (x : Fin n) (hx : x∈W) (y : Fin n) (hy : y∈W) :
      ¬(relation G).Adj x y := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
    exact independent a ha b hb
  have together (x : Fin n) (hx : x∈T∪W) (y : Fin n) (hy : y∈T∪W) :
      ¬(relation G).Adj x y := by
    rcases Finset.mem_union.mp hx with xt|xw <;> rcases Finset.mem_union.mp hy with yt|yw
    · exact tIndependent x xt y yt
    · obtain ⟨v,atU,rfl⟩ := Finset.mem_map.mp yw
      exact free x (sub xt) v atU
    · obtain ⟨v,atU,rfl⟩ := Finset.mem_map.mp xw
      exact fun e=>free y (sub yt) v atU ((relation G).symmetric e)
    exact wIndependent x xw y yw
  have maximum := stable (T∪W) together
  rw [Finset.card_union_of_disjoint apart,size,show W.card=U.card from Finset.card_map _] at maximum
  omega

#print axioms account
#print axioms stable_bound
end Erdos556External.C13Order49HeptagonJointLedger
