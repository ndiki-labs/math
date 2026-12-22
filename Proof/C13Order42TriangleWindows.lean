module
public meta import Lean.PrivateName
import all C13Order41ContactPaid

/-! Christian Hissibini, private. At a triangular 11-edge return,
every six-contact row excludes five-contact neighbours. Its possible
four-contact neighbours all have the same support, which has an edge. -/
namespace Erdos556External.C13Order42TriangleWindows

open C13Order41ContactModel (V edge graph connects admissible width)
open C13Order41ContactEmbedding (ModeOf embedding)
open C13Order41ContactPaid (support contactCount)
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C12ShortCircumference (relation)
open C13Order49AnchorWindows (contacts contact_iff)
open Erdos556.OddWindows (Path)
open RamseyC12
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

macro "contact41%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order41ContactModel name.getId))
macro "paid41%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order41ContactPaid name.getId))

private def model (k : Nat) : List (List (V 0)) :=
  ((contact41% Erdos556External.C13Order41ContactModel.domains) 0 k).filter
    (fun S=> !(S.any (fun a=>S.any (connects 0 11 a))))

private def linked (S W : List (V 0)) : Bool :=
  S.any (fun a=>W.any (connects 0 10 a))

private def arm (S : List (V 0)) : List (List (V 0)) :=
  (model 4).filter (fun W=> !(linked S W))

private theorem no_high_link :
    (model 6).all (fun S=>(model 5).all (linked S))=true := by decide +kernel

private theorem unique_arm :
    (model 6).all (fun S=>decide ((arm S).length≤1))=true := by decide +kernel

private theorem arm_edge :
    (model 6).all (fun S=>(arm S).all (fun W=>W.any (fun i=>W.any (edge 0 i))))=true := by decide +kernel

private theorem contact {n : Nat} {G : Graph n} {T : Triangular G} (h : ModeOf T 0)
    {z : Fin n} {S : List (V 0)} (sub : S.Sublist (support h z)) {a : V 0} (here : a∈S) :
    a∈contacts G (embedding h) z :=
  (paid41% Erdos556External.C13Order41ContactPaid.member) h sub here

private theorem impossible_single {n : Nat} {G : Graph n} {T : Triangular G} (h : ModeOf T 0)
    {z : Fin n} (outside : z∈exterior T) (avoid : ¬G.ContainsCycle 13)
    {i j : V 0} (a : i∈contacts G (embedding h) z) (b : j∈contacts G (embedding h) z) :
    connects 0 11 i j=false := by
  apply Bool.eq_false_of_ne_true
  intro yes
  let F : Fin 1 ↪ Fin n := ⟨fun _=>z,fun i j _=>(Fin.eq_zero i).trans (Fin.eq_zero j).symm⟩
  have sep : Disjoint (Set.range (embedding h)) (Set.range F) := Set.disjoint_left.mpr (by
    rintro _ here ⟨i,rfl⟩
    exact (paid41% Erdos556External.C13Order41ContactPaid.fresh) h outside here)
  let walk : Path (relation (G.induced F F.injective)).Adj 1 := ⟨id,fun _ _ e=>e,fun i=>Fin.elim0 i⟩
  exact C13Order49AnchorWindows.conflict G (graph 0) (embedding h) F sep
    (C13Order41ContactEmbedding.edges h) walk 0 0 (by decide) (by decide) avoid a b
    (C13Order41ContactModel.path 0 11 (Or.inr rfl) i j yes)

private theorem fits {n : Nat} {G : Graph n} {T : Triangular G} (h : ModeOf T 0) {z : Fin n}
    (outside : z∈exterior T) (avoid : ¬G.ContainsCycle 13)
    {S : List (V 0)} (sub : S.Sublist (support h z)) {k : Nat} (size : S.length=k) :
    S∈model k := by
  apply List.mem_filter.mpr
  refine ⟨(contact41% Erdos556External.C13Order41ContactModel.member) 0
    ((paid41% Erdos556External.C13Order41ContactPaid.support_subset) h sub) size
    ((paid41% Erdos556External.C13Order41ContactPaid.permitted) h outside sub),?_⟩
  rw [Bool.not_eq_true']
  apply Bool.eq_false_of_ne_true
  intro yes
  obtain ⟨a,ha,got⟩ := List.any_eq_true.mp yes
  obtain ⟨b,hb,join⟩ := List.any_eq_true.mp got
  exact Bool.false_ne_true ((impossible_single h outside avoid (contact h sub ha) (contact h sub hb)).symm.trans join)

private theorem no_link_edge {n : Nat} {G : Graph n} {T : Triangular G} (h : ModeOf T 0)
    {x y : Fin n} (hx : x∈exterior T) (hy : y∈exterior T) (avoid : ¬G.ContainsCycle 13)
    (adj : (relation G).Adj x y) {S W : List (V 0)}
    (s : S.Sublist (support h x)) (w : W.Sublist (support h y)) : linked S W=false := by
  apply Bool.eq_false_of_ne_true
  intro yes
  obtain ⟨a,ha,got⟩ := List.any_eq_true.mp yes
  obtain ⟨b,hb,join⟩ := List.any_eq_true.mp got
  have ne : x≠y := fun e=>(relation G).loopless y (e ▸ adj)
  let F : Fin 2 ↪ Fin n := ⟨![x,y],by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all⟩
  have separate : Disjoint (Set.range (embedding h)) (Set.range F) := Set.disjoint_left.mpr (by
    rintro _ here ⟨i,rfl⟩
    fin_cases i
    · exact (paid41% Erdos556External.C13Order41ContactPaid.fresh) h hx here
    exact (paid41% Erdos556External.C13Order41ContactPaid.fresh) h hy here)
  let walk : Path (relation (G.induced F F.injective)).Adj 2 := ⟨id,fun _ _ e=>e,fun i=>by fin_cases i;exact adj⟩
  exact C13Order49AnchorWindows.conflict G (graph 0) (embedding h) F separate
    (C13Order41ContactEmbedding.edges h) walk 0 1 (by decide) (by decide) avoid
    (contact h s ha) (contact h w hb) (C13Order41ContactModel.path 0 10 (Or.inl rfl) a b join)

theorem no_high_neighbour {n : Nat} {G : Graph n} {T : Triangular G} (h : ModeOf T 0)
    {x y : Fin n} (hx : x∈exterior T) (hy : y∈exterior T) (avoid : ¬G.ContainsCycle 13)
    (degX : 6≤(support h x).length) (degY : 5≤(support h y).length) :
    ¬(relation G).Adj x y := by
  intro adj
  let S := (support h x).take 6
  let W := (support h y).take 5
  have s : S.Sublist (support h x) := List.take_sublist _ _
  have w : W.Sublist (support h y) := List.take_sublist _ _
  have sHere := fits h hx avoid s (show S.length=6 from by simp [S,degX])
  have wHere := fits h hy avoid w (show W.length=5 from by simp [W,degY])
  have yes := List.all_eq_true.mp (List.all_eq_true.mp no_high_link S sHere) W wHere
  rw [no_link_edge h hx hy avoid adj s w] at yes
  contradiction

theorem equal_supports {n : Nat} {G : Graph n} {T : Triangular G} (h : ModeOf T 0)
    {x y z : Fin n} (hx : x∈exterior T) (hy : y∈exterior T) (hz : z∈exterior T)
    (avoid : ¬G.ContainsCycle 13) (degX : 6≤(support h x).length)
    (degY : (support h y).length=4) (degZ : (support h z).length=4)
    (xy : (relation G).Adj x y) (xz : (relation G).Adj x z) :
    ∃ a∈support h y,∃ b∈support h y,
      a∈support h z ∧ b∈support h z ∧ (graph 0).Adj a b := by
  let S := (support h x).take 6
  have s : S.Sublist (support h x) := List.take_sublist _ _
  have sHere := fits h hx avoid s (show S.length=6 from by simp [S,degX])
  have ySame := List.Sublist.refl (support h y)
  have zSame := List.Sublist.refl (support h z)
  have armY : support h y∈arm S := List.mem_filter.mpr
    ⟨fits h hy avoid ySame degY,(Bool.not_eq_true' _).mpr (no_link_edge h hx hy avoid xy s ySame)⟩
  have armZ : support h z∈arm S := List.mem_filter.mpr
    ⟨fits h hz avoid zSame degZ,(Bool.not_eq_true' _).mpr (no_link_edge h hx hz avoid xz s zSame)⟩
  have atMost : (arm S).length≤1 := of_decide_eq_true (List.all_eq_true.mp unique_arm S sHere)
  have same : support h y=support h z := by
    cases hs : arm S with
    | nil => simp [hs] at armY
    | cons first rest =>
      rw [hs] at atMost armY armZ
      have empty : rest=[] := List.eq_nil_of_length_eq_zero (by simpa using atMost)
      rw [empty] at armY armZ
      exact (List.mem_singleton.mp armY).trans (List.mem_singleton.mp armZ).symm
  obtain ⟨a,ha,got⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp arm_edge S sHere) _ armY)
  obtain ⟨b,hb,inside⟩ := List.any_eq_true.mp got
  exact ⟨a,ha,b,hb,same ▸ ha,same ▸ hb,inside⟩

#print axioms no_high_neighbour
#print axioms equal_supports
end Erdos556External.C13Order42TriangleWindows

