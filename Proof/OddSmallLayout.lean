module
import all OddSmallSelection
import all OddSmallShortObstruction
import all Erdos556External.OddFixedActualLayerStop188
namespace Erdos556External.OddSmallSelection
open Erdos556 RamseyC9 OddFixedActualLayerStop188
open BipartiteLayerTransport ActualBipartiteLayers SaturatedExterior ExteriorPartitionBudget
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {m : Nat} {c : (Col m)} {b : Fin 3}

theorem layout (enough : 12≤m) (sym : ∀ x y,c x y=c y x) (free : ¬MonochromaticCycle (2*m+1) c)
    (S : Stop (m:=m) c b) (i : Bool) :
    Layout c b (S.sides i).toFinset (S.sides (!i)).toFinset (exterior S.sides).toFinset
      (simpleDomain S.sides (exterior S.sides) c b).toFinset := by
  classical
  let sides := S.sides
  let W := exterior sides
  have outside : ∀ x∈W,x∉pool sides :=
    fun x hx=>((DistinctRepresentatives.mem_available x (List.finRange _) _).mp hx).2
  have atPool {x : (V m)} (h : x∈(sides i).toFinset∪(sides (!i)).toFinset) : x∈pool sides := by
    cases i <;> simp only [pool,Bool.not_true,Bool.not_false,List.mem_append,Finset.mem_union,
      List.mem_toFinset] at h ⊢
    · exact h
    exact h.symm
  have split := List.nodup_append.mp S.distinct
  have apart : ∀ k,∀ x∈sides k,∀ y∈sides (!k),x≠y := by
    intro k x hx y hy
    cases k
    · exact split.2.2 x hx y hy
    exact (split.2.2 y hy x hx).symm
  have low : S.lower≤2*m-4 := S.room
  have ndW : W.Nodup := (List.nodup_finRange _).filter _
  obtain ⟨_,sub,_,_,one⟩ := simple_domain_data (m:=m) (by omega) sides W ndW apart outside
    c sym b S.paths (by omega) (Nat.le_refl _) free
  refine ⟨enough,sym,free,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun x hx y hy=>S.independent _ x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)
  · exact fun x hx y hy=>S.independent _ x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)
  · exact fun x hx hy=>apart i x (List.mem_toFinset.mp hx) x (List.mem_toFinset.mp hy) rfl
  · exact fun x hx h=>outside x (List.mem_toFinset.mp hx) (atPool h)
  · exact fun _ h=>List.mem_toFinset.mpr (sub (List.mem_toFinset.mp h))
  · exact fun w hw x hx y hy=>one w (List.mem_toFinset.mp hw) x (atPool hx) y (atPool hy)
  · rintro w hw ⟨y,hy,wy⟩ ⟨x,hx,wx⟩
    exact BipartiteLayerCleaning.no_opposite_touches (m:=m) (by omega) sides apart c sym b S.paths
      (by omega) (Nat.le_refl _) free w (outside w (List.mem_toFinset.mp hw)) i
      x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) wx wy
  · intro v hv w hw diff edge x hx y hy ex ey
    exact OddSmallShortObstruction.same enough sides c sym b S.paths low free (!i) v w
      (outside v (List.mem_toFinset.mp hv)) (outside w (List.mem_toFinset.mp hw))
      diff x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) ex ey edge
  rintro v hv ⟨y,hy,ev⟩ w hw u hu d e f edge ⟨x,hx,eu⟩ step
  exact OddSmallShortObstruction.opposite enough sides c sym b S.paths low free i u w v
    (outside u (List.mem_toFinset.mp hu)) (outside w (List.mem_toFinset.mp hw))
    (outside v (List.mem_toFinset.mp hv)) f.symm e.symm d.symm
    x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)
    (apart _ _ (List.mem_toFinset.mp hx) _ (List.mem_toFinset.mp hy))
    eu ev ((sym u w).trans step) ((sym w v).trans edge)

theorem multiple_hits (sides : Bool→List (V m)) (xs : List (V m)) (u : (V m))
    (multi : u∈multipleDomain sides xs c b) (i : Bool) (none : ¬hits c b (sides (!i)).toFinset u) :
    ∀ y : (V m),∃ t∈(sides i).toFinset,c u t=b ∧ t≠y := by
  have mem := of_decide_eq_true (List.mem_filter.mp multi).2
  have both : TwoAttachments (fun x y=>c x y=b) (sides i) u := by
    have options : u∈multiple sides xs c b i ∨ u∈multiple sides xs c b (!i) := by
      cases i
      · exact List.mem_append.mp mem
      exact (List.mem_append.mp mem).symm
    rcases options with left|right
    · exact ((mem_multiple _ _ _ _ _ _).mp left).2
    obtain ⟨a,ha,_,_,_,edge,_⟩ := ((mem_multiple _ _ _ _ _ _).mp right).2
    exact (none ⟨a,List.mem_toFinset.mpr ha,edge⟩).elim
  intro y
  obtain ⟨t,ht,e,d⟩ := choose_attachment_avoiding both y
  exact ⟨t,List.mem_toFinset.mpr ht,e,d⟩

#print axioms layout
#print axioms multiple_hits
end Erdos556External.OddSmallSelection
