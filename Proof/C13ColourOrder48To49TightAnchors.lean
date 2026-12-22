module
import all C13ColourOrder49FiveNineteen
import all C13Order48To49LongLightCharge

/-! Couple the tighter straight-ear anchor bound with the existing
light-row estimates on the three next terminal profiles. -/
namespace Erdos556External.C13ColourOrder48To49TightAnchors

open RamseyC12 C12CliqueExteriorPaths
open C13ColourSmallCliqueReturns (Triangular)
open C13ColourSmallCliqueProfileFrontier (Survives)
open C13ColourOrder48TriangleEleven (LargeExterior)
open C13SmallCliqueMarkedBlocks (clique)
open C13SmallCliquePhysicalCut (exterior marked light degree)
open C13SmallCliqueEarGeometry (slots)
open C13Order47LongLightCharge (high)
open C13SmallCliqueExteriorCaps (cap)
open C13ColourBlockFrontier (booleanView)
open C13BipartiteBlock (StableCap)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def crown (mode : Fin 3) : Fin 3 := if mode=2 then 1 else 2
private def order (mode : Fin 3) : Nat := if mode=0 then 48 else 49
private def index (mode : Fin 3) : Fin 12 := if mode=0 then 6 else 7
private def routeLength (mode : Fin 3) : Nat := (index mode).val+11
private def width (mode : Fin 3) : Nat := order mode-clique (crown mode)-routeLength mode-1
private def ret (mode : Fin 3) : Nat := if mode=2 then 3 else 2

private def lightLimit (mode : Fin 3) (l u : Nat) : Nat :=
  (ret mode-1)*u/2+u*(l-u)+SimpleGraph.turanNumber (l-u) (clique (crown mode))

private def wholeLimit (mode : Fin 3) (w u : Nat) : Nat :=
  if ret mode=2 then min (cap w) (cap (w-u)+(w-u)+u/2) else cap w

private theorem lightBounds {n : Nat} {G : Graph n} {T : Triangular G} (mode : Fin 3)
    (tag : T.a=crown mode) (length : T.route.length=routeLength mode)
    (room : (exterior T).card≤34) (avoid : ¬G.ContainsCycle 13) :
    let W := exterior T
    let L := light T
    let U := high T
    (∑ z∈L,((attachments G T.vertices z).card+(slots T.route z).card))≤5*L.card+U.card ∧
      G.edgeCountIn L.toList≤lightLimit mode L.card U.card ∧
      G.edgeCountIn W.toList≤wholeLimit mode W.card U.card := by
  have hSub : high T⊆light T := Finset.filter_subset _ _
  have equal : (light T\high T).card=(light T).card-(high T).card :=
    Finset.card_sdiff_of_subset hSub
  have bill := C13SmallCliqueExteriorCaps.paid G (exterior T) room avoid
  fin_cases mode
  · obtain ⟨fees,edges,split,_⟩ := C13Order47LongLightCharge.paid T 2 length tag avoid room
    refine ⟨fees,?_,le_min bill (split rfl)⟩
    rw [equal,tag] at edges
    exact edges
  · obtain ⟨fees,edges,split,_⟩ := C13Order47LongLightCharge.paid T 3 length tag avoid room
    refine ⟨fees,?_,le_min bill (split rfl)⟩
    rw [equal,tag] at edges
    exact edges
  · obtain ⟨fees,edges,_,_⟩ := C13Order48To49LongLightCharge.paid T 1 length tag avoid room
    refine ⟨fees,?_,bill⟩
    rw [equal,tag] at edges
    exact edges

private theorem numbers (mode : Fin 3) :
    ∀ m : Fin 27, m.val≤width mode → ∀ u : Fin 27, u.val≤width mode-m.val →
    C13TightAnchorReturn.scoreWith (crown mode) (index mode) (width mode) m.val
      (min (cap (width mode-m.val)) (lightLimit mode (width mode-m.val) u.val))
      (wholeLimit mode (width mode) u.val) (5*(width mode-m.val)+u.val)≤389 := by
  fin_cases mode <;>
    simp only [C13TightAnchorReturn.scoreWith,C13TightAnchorReturn.outerEdges,
      lightLimit,SimpleGraph.turanNumber_eq] <;> decide +kernel

private theorem excludes {n : Nat} {G : Graph n} {T : Triangular G} (S : Survives T)
    (mode : Fin 3) (atOrder : n=order mode) (tag : T.a=crown mode)
    (length : T.route.length=routeLength mode) (avoid : ¬G.ContainsCycle 13)
    (floor : C13OddRimBudget.manuscriptFloor n≤G.edgeCount) : False := by
  have fitOrder : ∀ m : Fin 3,order m≤49 := by decide
  obtain ⟨balance,_,_,_,_,_⟩ := C13SmallCliqueBudget.paid T S.debits S.index S.actual
    (atOrder.trans_le (fitOrder mode)) avoid
  let W := exterior T
  let M := marked T
  let L := light T
  let U := high T
  have mSub : M⊆W := Finset.filter_subset _ _
  have lSub : L⊆W := Finset.sdiff_subset
  have uSub : U⊆L := Finset.filter_subset _ _
  have mFit := Finset.card_le_card mSub
  have lFit := Finset.card_le_card lSub
  have uFit := Finset.card_le_card uSub
  have lSize : L.card=W.card-M.card := Finset.card_sdiff_of_subset mSub
  change clique T.a+T.route.length+1+M.card+L.card=n at balance
  have cSize := congrArg clique tag
  have wSize : W.card=width mode := by
    unfold width
    clear * - cSize length atOrder balance mFit lSize
    omega
  have wBound : ∀ m : Fin 3,width m≤26 := by decide
  have wRoom : W.card≤34 := wSize.trans_le ((wBound mode).trans (by decide))
  have room : 2*(degree T.a-1)≤W.card := by
    rw [tag,wSize]
    exact (by decide : ∀ m : Fin 3,2*(degree (crown m)-1)≤width m) mode
  obtain ⟨fees,edges,whole⟩ := lightBounds mode tag length wRoom avoid
  have paid := C13TightAnchorReturn.paidWith T (index mode) length.symm wRoom room avoid
    (le_min (C13SmallCliqueExteriorCaps.paid G L (lFit.trans wRoom) avoid) edges) whole fees
  change G.edgeCount≤C13TightAnchorReturn.scoreWith T.a (index mode) W.card M.card
    (min (cap L.card) (lightLimit mode L.card U.card))
    (wholeLimit mode W.card U.card) (5*L.card+U.card) at paid
  rw [lSize,wSize] at paid
  have paid' := (congrArg (fun a=>C13TightAnchorReturn.scoreWith a (index mode) (width mode) M.card
    (min (cap (width mode-M.card)) (lightLimit mode (width mode-M.card) U.card))
    (wholeLimit mode (width mode) U.card) (5*(width mode-M.card)+U.card)) tag) ▸ paid
  have atSmall : W.card≤26 := wSize.trans_le (wBound mode)
  have exactBound := numbers mode ⟨M.card,by omega⟩ (by change M.card≤width mode;omega)
    ⟨U.card,by omega⟩ (by change U.card≤width mode-M.card;omega)
  have minOrder : ∀ m : Fin 3,391≤C13OddRimBudget.manuscriptFloor (order m) := by decide
  have dense := ((congrArg C13OddRimBudget.manuscriptFloor atOrder).symm ▸ minOrder mode).trans floor
  exact (Nat.not_le_of_gt (by decide : 389<391)) (dense.trans (paid'.trans exactBound))

theorem reduce (colour : Erdos556.EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬Erdos556.MonochromaticCycle 13 colour) : ∃ (c : Fin 3),
      let H := RamseyC9.colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H, ∃ B : RamseyC9.VertexSubset 49,
      B∈D.decomposition.blocks ∧ 48≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (¬∃ f : Fin 6 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      (∃ T : Triangular G,Nonempty (Survives T) ∧
        (B.order=48→(T.a=0→T.route.length≤16) ∧
          (T.a=1→T.route.length≤16) ∧ (T.a=2→T.route.length≤16)) ∧
        (B.order=49→(T.a=1→T.route.length≤17) ∧ (T.a=2→T.route.length≤17)) ∧
        (B.order=48→T.a=0→T.route.length=11→LargeExterior T)) := by
  obtain ⟨c,D,B,mem,lo,floor,two,noCycle,stable,noSix,T,⟨S⟩,at48,at49,out⟩ :=
    C13ColourOrder49FiveNineteen.reduce colour symm avoid
  refine ⟨c,D,B,mem,lo,floor,two,noCycle,stable,noSix,T,⟨S⟩,?_ ,?_,out⟩
  · intro order
    refine ⟨(at48 order).1,(at48 order).2.1,?_⟩
    intro tag
    have top := (at48 order).2.2 tag
    by_contra! long
    exact excludes S 0 order tag (by change T.route.length=17;omega) noCycle floor
  · intro order
    constructor
    · intro tag
      have top := (at49 order).1 tag
      by_contra! long
      exact excludes S 2 order tag (by change T.route.length=18;omega) noCycle floor
    · intro tag
      have top := (at49 order).2 tag
      by_contra! long
      exact excludes S 1 order tag (by change T.route.length=18;omega) noCycle floor

#print axioms reduce
end Erdos556External.C13ColourOrder48To49TightAnchors
