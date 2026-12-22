module
public meta import Lean.PrivateName
import all C26Long8Cache3
import all C26Long8Cache4
import all C28Long8Cache4
import all C24LongNumeric
import all C28LongCover

namespace Erdos556External.TeamC24Long8
open C28LongRuleData C24LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

macro "C24Long8Cache5Imported%" moduleName:ident declaration:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore moduleName.getId.eraseMacroScopes
    declaration.getId.eraseMacroScopes))

private theorem qRoof : 8≤9 := by decide

private def r230 : Rule 8 := ⟨1,36344967696,7,122958352,0,7,[⟨(0,1),581519483280⟩,⟨(0,3),568385938320⟩,⟨(0,4),580126135440⟩,⟨(0,5),558738130320⟩,⟨(0,7),568381806480⟩,⟨(1,2),581519485200⟩,⟨(1,7),559223830800⟩,⟨(2,3),581519512080⟩,⟨(2,5),581486088720⟩,⟨(2,7),568381839120⟩,⟨(3,4),581519880720⟩,⟨(3,7),568386466320⟩,⟨(4,5),581524795920⟩,⟨(4,7),582309261840⟩,⟨(5,7),568436601360⟩],[⟨[⟨(0,2),36344967696,0,2⟩,⟨(1,3),36344967696,1,3⟩],[⟨(0,2),(1,3),2,9304312255120⟩]⟩,⟨[⟨(1,4),36344967696,1,4⟩,⟨(2,4),36344967696,2,4⟩,⟨(3,5),36344967696,3,5⟩],[⟨(1,4),(2,4),1,581484300560⟩,⟨(1,4),(3,5),1,581525784848⟩,⟨(2,4),(3,5),2,9304412557840⟩]⟩,⟨[⟨(1,5),34951489296,1,4⟩],[]⟩]⟩
private theorem ready230 : r230.valid (C28ChordBounds.chord 1329238137067094263879167661454917634)=true :=
  C28LongCover.complete r230 (C28ChordBounds.chord 1329238137067094263879167661454917634) (by decide +kernel) (C28LongCover.check_sound r230 (by decide +kernel))
theorem value230 : Target.{u} 8 21 4 1329238137067094263879167661454917634 1329258419786186467226864378894352870 :=
  C24LongNumeric.leaf r230 (by decide) (by decide) (by decide) ready230 (by decide +kernel) (by decide +kernel)
private abbrev r231 : Rule 8 :=
  C24Long8Cache5Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.r151
private theorem ready231 : r231.valid (C28ChordBounds.chord 1329238137221836768771824697787809794)=true :=
  C24Long8Cache5Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.ready151
theorem value231 : Target.{u} 8 21 4 1329238137221836768771824697787809794 1329258419940927791446836316843803110 :=
  C24LongNumeric.leaf r231 (by decide) (by decide) (by decide) ready231 (by decide +kernel) (by decide +kernel)
private def r232 : Rule 8 := ⟨1,36344967696,5,484401,1,7,[⟨(1,4),581517396240⟩,⟨(1,6),567780272400⟩,⟨(1,7),567780210960⟩,⟨(3,4),581519880720⟩,⟨(3,6),568402194960⟩,⟨(3,7),568386466320⟩,⟨(4,6),581273137680⟩,⟨(6,7),582342685200⟩],[⟨[⟨(1,3),36344967696,1,3⟩,⟨(4,7),36344967696,4,7⟩],[⟨(1,3),(4,7),2,9115905702160⟩]⟩]⟩
private theorem ready232 : r232.valid (C28ChordBounds.chord 1329238137221836768771824835226763266)=true :=
  C28LongCover.complete r232 (C28ChordBounds.chord 1329238137221836768771824835226763266) (by decide +kernel) (C28LongCover.check_sound r232 (by decide +kernel))
theorem value232 : Target.{u} 8 21 4 1329238137221836768771824835226763266 1329258419940927791446836454282756582 :=
  C24LongNumeric.leaf r232 (by decide) (by decide) (by decide) ready232 (by decide +kernel) (by decide +kernel)
private abbrev r233 : Rule 8 :=
  C24Long8Cache5Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.r152
private theorem ready233 : r233.valid (C28ChordBounds.chord 1329238137221837949363445415199113218)=true :=
  C24Long8Cache5Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.ready152
theorem value233 : Target.{u} 8 21 4 1329238137221837949363445415199113218 1329258419940928972038457171694060006 :=
  C24LongNumeric.leaf r233 (by decide) (by decide) (by decide) ready233 (by decide +kernel) (by decide +kernel)
private def r234 : Rule 8 := ⟨1,36344967696,5,414769,1,6,[⟨(1,3),568386009360⟩,⟨(1,5),567782299920⟩,⟨(1,6),580412336400⟩,⟨(3,4),581519880720⟩,⟨(3,5),567897649680⟩,⟨(3,6),568402194960⟩,⟨(4,5),581524795920⟩,⟨(4,6),581273137680⟩,⟨(5,6),581587710480⟩],[⟨[⟨(1,4),36344967696,1,4⟩],[]⟩]⟩
private theorem ready234 : r234.valid (C28ChordBounds.chord 1329238137221836768771825247543623682)=true :=
  C28LongCover.complete r234 (C28ChordBounds.chord 1329238137221836768771825247543623682) (by decide +kernel) (C28LongCover.check_sound r234 (by decide +kernel))
theorem value234 : Target.{u} 8 21 4 1329238137221836768771825247543623682 1329258419940928972038457721449873894 :=
  C24LongNumeric.leaf r234 (by decide) (by decide) (by decide) ready234 (by decide +kernel) (by decide +kernel)
private def r235 : Rule 8 := ⟨1,36344967696,6,7754802,2,7,[⟨(2,3),581519512080⟩,⟨(2,4),581519876880⟩,⟨(2,6),568402191120⟩,⟨(2,7),568386462480⟩,⟨(3,4),581519880720⟩,⟨(3,6),568402194960⟩,⟨(3,7),568386466320⟩,⟨(4,5),581524795920⟩,⟨(4,6),581273137680⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩],[⟨[⟨(2,5),36344967696,2,5⟩,⟨(4,7),36344967696,4,7⟩],[⟨(2,5),(4,7),2,9115906155280⟩]⟩,⟨[⟨(3,5),36344967696,3,5⟩],[]⟩,⟨[⟨(5,7),36344967696,5,7⟩],[]⟩]⟩
private theorem ready235 : r235.valid (C28ChordBounds.chord 1329238137221836768771824697788334082)=true :=
  C28LongCover.complete r235 (C28ChordBounds.chord 1329238137221836768771824697788334082) (by decide +kernel) (C28LongCover.check_sound r235 (by decide +kernel))
theorem value235 : Target.{u} 8 21 4 1329238137221836768771824697788334082 1329258419940928972038457721450398182 :=
  C24LongNumeric.leaf r235 (by decide) (by decide) (by decide) ready235 (by decide +kernel) (by decide +kernel)
private abbrev r236 : Rule 8 :=
  C24Long8Cache5Imported% C26Long8Cache3 Erdos556External.TeamC26Long8.r169
private theorem ready236 : r236.valid (C28ChordBounds.chord 1329238137221836768843882291825737730)=true :=
  C24Long8Cache5Imported% C26Long8Cache3 Erdos556External.TeamC26Long8.ready169
theorem value236 : Target.{u} 8 21 4 1329238137221836768843882291825737730 1329258419940928972110514765732512230 :=
  C24LongNumeric.leaf r236 (by decide) (by decide) (by decide) ready236 (by decide +kernel) (by decide +kernel)
private def r237 : Rule 8 := ⟨1,36344967696,5,414769,1,6,[⟨(1,3),568386009360⟩,⟨(1,4),563301665040⟩,⟨(1,5),567782299920⟩,⟨(1,6),580412336400⟩,⟨(3,4),581519880720⟩,⟨(3,5),567897649680⟩,⟨(3,6),568402194960⟩,⟨(4,5),581524795920⟩,⟨(4,6),581273137680⟩,⟨(5,6),581587710480⟩],[]⟩
private theorem ready237 : r237.valid (C28ChordBounds.chord 1329238137221836768843882841581551618)=true :=
  C28LongCover.complete r237 (C28ChordBounds.chord 1329238137221836768843882841581551618) (by decide +kernel) (C28LongCover.check_sound r237 (by decide +kernel))
theorem value237 : Target.{u} 8 21 4 1329238137221836768843882841581551618 1329258419940928972110515315488326118 :=
  C24LongNumeric.leaf r237 (by decide) (by decide) (by decide) ready237 (by decide +kernel) (by decide +kernel)
private abbrev r238 : Rule 8 :=
  C24Long8Cache5Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.r179
private theorem ready238 : r238.valid (C28ChordBounds.chord 1329238137221836768780831897042550786)=true :=
  C24Long8Cache5Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.ready179
theorem value238 : Target.{u} 8 21 4 1329238137221836768780831897042550786 1329258419940928972119521346511962598 :=
  C24LongNumeric.leaf r238 (by decide) (by decide) (by decide) ready238 (by decide +kernel) (by decide +kernel)
private def r239 : Rule 8 := ⟨1,36344967696,6,7750433,1,7,[⟨(1,2),581519485200⟩,⟨(1,6),559223892240⟩,⟨(1,7),559223830800⟩,⟨(2,3),581519512080⟩,⟨(2,4),581518529040⟩,⟨(2,6),567832646160⟩,⟨(2,7),567831663120⟩,⟨(3,4),581519880720⟩,⟨(3,6),568402194960⟩,⟨(3,7),568386466320⟩,⟨(4,6),581273137680⟩,⟨(4,7),569475674640⟩,⟨(6,7),582342685200⟩],[⟨[⟨(1,3),36344967696,1,3⟩],[]⟩,⟨[⟨(1,4),36344967696,1,4⟩],[]⟩]⟩
private theorem ready239 : r239.valid (C28ChordBounds.chord 1329238137221836768780832996554178562)=true :=
  C28LongCover.complete r239 (C28ChordBounds.chord 1329238137221836768780832996554178562) (by decide +kernel) (C28LongCover.check_sound r239 (by decide +kernel))
theorem value239 : Target.{u} 8 21 4 1329238137221836768780832996554178562 1329258419940928972119522446023590374 :=
  C24LongNumeric.leaf r239 (by decide) (by decide) (by decide) ready239 (by decide +kernel) (by decide +kernel)
private def r240 : Rule 8 := ⟨1,36344967696,6,7750433,1,7,[⟨(1,2),581519485200⟩,⟨(1,3),581519423760⟩,⟨(1,4),581518379280⟩,⟨(1,6),567528614160⟩,⟨(1,7),567528552720⟩,⟨(2,3),581519512080⟩,⟨(2,4),581518529040⟩,⟨(2,6),567832646160⟩,⟨(2,7),567831663120⟩,⟨(3,4),581519880720⟩,⟨(3,6),568402194960⟩,⟨(3,7),568386466320⟩,⟨(4,6),581273137680⟩,⟨(4,7),569475674640⟩,⟨(6,7),582342685200⟩],[]⟩
private theorem ready240 : r240.valid (C28ChordBounds.chord 1329238137221836768780831965762027522)=true :=
  C28LongCover.complete r240 (C28ChordBounds.chord 1329238137221836768780831965762027522) (by decide +kernel) (C28LongCover.check_sound r240 (by decide +kernel))
theorem value240 : Target.{u} 8 21 4 1329238137221836768780831965762027522 1329258419940928972119522514743067110 :=
  C24LongNumeric.leaf r240 (by decide) (by decide) (by decide) ready240 (by decide +kernel) (by decide +kernel)
private def r241 : Rule 8 := ⟨1,36344967696,6,6636320,0,6,[⟨(0,3),568401666960⟩,⟨(0,4),581264618640⟩,⟨(0,5),581450286480⟩,⟨(0,6),581233153680⟩,⟨(2,3),581519512080⟩,⟨(2,5),567784338960⟩,⟨(2,6),581233186320⟩,⟨(3,4),581519880720⟩,⟨(3,6),568402194960⟩,⟨(4,5),581524795920⟩,⟨(4,6),581273137680⟩,⟨(5,6),581587710480⟩],[⟨[⟨(0,2),36344967696,0,2⟩,⟨(3,5),36344967696,3,5⟩],[⟨(0,2),(3,5),2,9086631809680⟩]⟩,⟨[⟨(2,4),36344967696,2,4⟩],[]⟩]⟩
private theorem ready241 : r241.valid (C28ChordBounds.chord 1329238137221836768771824697792004098)=true :=
  C28LongCover.complete r241 (C28ChordBounds.chord 1329238137221836768771824697792004098) (by decide +kernel) (C28LongCover.check_sound r241 (by decide +kernel))
theorem value241 : Target.{u} 8 21 4 1329238137221836768771824697792004098 1329258419940928972119522514747261414 :=
  C24LongNumeric.leaf r241 (by decide) (by decide) (by decide) ready241 (by decide +kernel) (by decide +kernel)
private abbrev r242 : Rule 8 :=
  C24Long8Cache5Imported% C26Long8Cache3 Erdos556External.TeamC26Long8.r188
private theorem ready242 : r242.valid (C28ChordBounds.chord 1329238137221836768789839096297291778)=true :=
  C24Long8Cache5Imported% C26Long8Cache3 Erdos556External.TeamC26Long8.ready188
theorem value242 : Target.{u} 8 21 4 1329238137221836768789839096297291778 1329258419940928972137536913256743398 :=
  C24LongNumeric.leaf r242 (by decide) (by decide) (by decide) ready242 (by decide +kernel) (by decide +kernel)
private def r243 : Rule 8 := ⟨2,36344967696,9,36344967696,0,8,[⟨(0,1),581519483280⟩,⟨(1,2),581519485200⟩,⟨(2,3),581519512080⟩,⟨(2,6),580698673680⟩,⟨(3,4),581519880720⟩,⟨(4,5),581524795920⟩,⟨(4,8),589574910480⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩,⟨(7,8),590395748880⟩],[⟨[⟨(0,2),36344967696,0,2⟩,⟨(1,3),36344967696,1,3⟩],[⟨(0,2),(1,3),2,9304312255120⟩]⟩,⟨[⟨(0,3),36344967696,0,3⟩],[]⟩,⟨[⟨(4,6),36344967696,4,6⟩,⟨(5,7),36344967696,5,7⟩],[⟨(4,6),(5,7),2,9321531585040⟩]⟩,⟨[⟨(4,7),36344967696,4,7⟩,⟨(5,8),36344967696,5,8⟩],[⟨(4,7),(5,8),2,9506500391440⟩]⟩,⟨[⟨(6,8),36344967696,6,8⟩],[]⟩]⟩
private theorem ready243 : r243.valid (C28ChordBounds.chord 1329238137067089541530698090799169538)=true :=
  C28LongCover.complete r243 (C28ChordBounds.chord 1329238137067089541530698090799169538) (by decide +kernel) (C28LongCover.check_sound r243 (by decide +kernel))
theorem value243 : Target.{u} 8 21 4 1329238137067089541530698090799169538 1329258419631435698183853815736566246 :=
  C24LongNumeric.leaf r243 (by decide) (by decide) (by decide) ready243 (by decide +kernel) (by decide +kernel)
private abbrev r244 : Rule 8 :=
  C24Long8Cache5Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.r183
private theorem ready244 : r244.valid (C28ChordBounds.chord 1329238137067089541530698090807558146)=true :=
  C24Long8Cache5Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.ready183
theorem value244 : Target.{u} 8 21 4 1329238137067089541530698090807558146 1329258419631435698183853815744954854 :=
  C24LongNumeric.leaf r244 (by decide) (by decide) (by decide) ready244 (by decide +kernel) (by decide +kernel)
private def r245 : Rule 8 := ⟨1,36344967696,5,414770,2,6,[⟨(2,3),581519512080⟩,⟨(2,6),580698673680⟩,⟨(3,4),581519880720⟩,⟨(3,6),580985106960⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩],[⟨[⟨(2,4),36344967696,2,4⟩,⟨(3,5),36344967696,3,5⟩],[⟨(2,4),(3,5),2,9304412557840⟩]⟩,⟨[⟨(2,5),36344967696,2,5⟩,⟨(4,6),36344967696,4,6⟩],[⟨(2,5),(4,6),2,9291262431760⟩]⟩]⟩
private theorem ready245 : r245.valid (C28ChordBounds.chord 1329238137067091902713939525621776386)=true :=
  C28LongCover.complete r245 (C28ChordBounds.chord 1329238137067091902713939525621776386) (by decide +kernel) (C28LongCover.check_sound r245 (by decide +kernel))
theorem value245 : Target.{u} 8 21 4 1329238137067091902713939525621776386 1329258419631438059367095250567561702 :=
  C24LongNumeric.leaf r245 (by decide) (by decide) (by decide) ready245 (by decide +kernel) (by decide +kernel)
private def r246 : Rule 8 := ⟨1,36344967696,5,414770,2,6,[⟨(2,3),581519512080⟩,⟨(2,4),572962148880⟩,⟨(2,6),580698673680⟩,⟨(3,4),581519880720⟩,⟨(4,5),581524795920⟩,⟨(4,6),572462150160⟩,⟨(5,6),581587710480⟩],[⟨[⟨(2,5),36344967696,2,5⟩,⟨(3,6),36344967696,3,6⟩],[⟨(2,5),(3,6),2,9305638408720⟩]⟩,⟨[⟨(3,5),36344967696,3,5⟩],[]⟩]⟩
private theorem ready246 : r246.valid (C28ChordBounds.chord 1329238137376574551352043159523950594)=true :=
  C28LongCover.complete r246 (C28ChordBounds.chord 1329238137376574551352043159523950594) (by decide +kernel) (C28LongCover.check_sound r246 (by decide +kernel))
theorem value246 : Target.{u} 8 21 4 1329238137376574551352043159523950594 1329258419940923069188440319292342758 :=
  C24LongNumeric.leaf r246 (by decide) (by decide) (by decide) ready246 (by decide +kernel) (by decide +kernel)
private def r247 : Rule 8 := ⟨1,36344967696,5,414770,2,6,[⟨(2,3),581519512080⟩,⟨(2,5),580699656720⟩,⟨(2,6),580698673680⟩,⟨(3,4),581519880720⟩,⟨(3,5),581504152080⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩],[⟨[⟨(2,4),36344967696,2,4⟩,⟨(3,6),36344967696,3,6⟩],[⟨(2,4),(3,6),2,9292804821520⟩]⟩,⟨[⟨(4,6),36344967696,4,6⟩],[]⟩]⟩
private theorem ready247 : r247.valid (C28ChordBounds.chord 1329238137067090722122318808210472962)=true :=
  C28LongCover.complete r247 (C28ChordBounds.chord 1329238137067090722122318808210472962) (by decide +kernel) (C28LongCover.check_sound r247 (by decide +kernel))
theorem value247 : Target.{u} 8 21 4 1329238137067090722122318808210472962 1329258419786181744869387402829627878 :=
  C24LongNumeric.leaf r247 (by decide) (by decide) (by decide) ready247 (by decide +kernel) (by decide +kernel)
private def r248 : Rule 8 := ⟨1,36344967696,5,414770,2,6,[⟨(2,3),581519512080⟩,⟨(2,5),580699656720⟩,⟨(2,6),580698673680⟩,⟨(3,4),581519880720⟩,⟨(3,5),581504152080⟩,⟨(3,6),581236765200⟩,⟨(4,5),581524795920⟩,⟨(4,6),581273137680⟩,⟨(5,6),581587710480⟩],[⟨[⟨(2,4),36344967696,2,4⟩],[]⟩]⟩
private theorem ready248 : r248.valid (C28ChordBounds.chord 1329238137221833227032991342572863490)=true :=
  C28LongCover.complete r248 (C28ChordBounds.chord 1329238137221833227032991342572863490) (by decide +kernel) (C28LongCover.check_sound r248 (by decide +kernel))
theorem value248 : Target.{u} 8 21 4 1329238137221833227032991342572863490 1329258419940924249780059937192018406 :=
  C24LongNumeric.leaf r248 (by decide) (by decide) (by decide) ready248 (by decide +kernel) (by decide +kernel)
private def r249 : Rule 8 := ⟨1,36344967696,5,344865,1,5,[⟨(1,2),581519485200⟩,⟨(1,4),559275133200⟩,⟨(1,5),559275071760⟩,⟨(2,3),581519512080⟩,⟨(2,5),580699656720⟩,⟨(3,4),581519880720⟩,⟨(3,5),581504152080⟩,⟨(4,5),581524795920⟩],[⟨[⟨(1,3),36344967696,1,3⟩,⟨(2,4),36344967696,2,4⟩],[⟨(1,3),(2,4),2,9304319080720⟩]⟩]⟩
private theorem ready249 : r249.valid (C28ChordBounds.chord 1329238137067090722122319907722100738)=true :=
  C28LongCover.complete r249 (C28ChordBounds.chord 1329238137067090722122319907722100738) (by decide +kernel) (C28LongCover.check_sound r249 (by decide +kernel))
theorem value249 : Target.{u} 8 21 4 1329238137067090722122319907722100738 1329258419940924249780061036703646182 :=
  C24LongNumeric.leaf r249 (by decide) (by decide) (by decide) ready249 (by decide +kernel) (by decide +kernel)
private def r250 : Rule 8 := ⟨1,36344967696,5,414770,2,6,[⟨(2,3),581519512080⟩,⟨(2,4),580732097040⟩,⟨(2,5),581486088720⟩,⟨(2,6),580698673680⟩,⟨(3,4),581519880720⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩],[⟨[⟨(3,5),36344967696,3,5⟩,⟨(4,6),36344967696,4,6⟩],[⟨(3,5),(4,6),2,9305656472080⟩]⟩,⟨[⟨(3,6),36344967696,3,6⟩],[]⟩]⟩
private theorem ready250 : r250.valid (C28ChordBounds.chord 1329238137067089541548712489308651522)=true :=
  C28LongCover.complete r250 (C28ChordBounds.chord 1329238137067089541548712489308651522) (by decide +kernel) (C28LongCover.check_sound r250 (by decide +kernel))
theorem value250 : Target.{u} 8 21 4 1329238137067089541548712489308651522 1329238137376575732033737518776844770 :=
  C24LongNumeric.leaf r250 (by decide) (by decide) (by decide) ready250 (by decide +kernel) (by decide +kernel)
theorem value726 : Target.{u} 8 21 4 1329238137067089541548712489308651530 1329258419631438059385109649067606506 :=
  C24LongNumeric.leaf r250 (by decide) (by decide) (by decide) ready250 (by decide +kernel) (by decide +kernel)
private abbrev r251 : Rule 8 :=
  C24Long8Cache5Imported% C26Long8Cache4 Erdos556External.TeamC26Long8.r216
private theorem ready251 : r251.valid (C28ChordBounds.chord 1329258419476693193219136436559937538)=true :=
  C24Long8Cache5Imported% C26Long8Cache4 Erdos556External.TeamC26Long8.ready216
theorem value251 : Target.{u} 8 21 4 1329258419476693193219136436559937538 1329258419786179383704161466028130786 :=
  C24LongNumeric.leaf r251 (by decide) (by decide) (by decide) ready251 (by decide +kernel) (by decide +kernel)
private def r253 : Rule 8 := ⟨1,36344967696,5,414770,2,6,[⟨(2,3),581519512080⟩,⟨(2,4),580732097040⟩,⟨(2,5),581486088720⟩,⟨(2,6),580698673680⟩,⟨(3,4),581519880720⟩,⟨(3,6),580985106960⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩],[⟨[⟨(3,5),36344967696,3,5⟩,⟨(4,6),36344967696,4,6⟩],[⟨(3,5),(4,6),2,9305656472080⟩]⟩]⟩
private theorem ready253 : r253.valid (C28ChordBounds.chord 1329238137067091902731953924131258370)=true :=
  C28LongCover.complete r253 (C28ChordBounds.chord 1329238137067091902731953924131258370) (by decide +kernel) (C28LongCover.check_sound r253 (by decide +kernel))
theorem value253 : Target.{u} 8 21 4 1329238137067091902731953924131258370 1329258419940924249798075435213128162 :=
  C24LongNumeric.leaf r253 (by decide) (by decide) (by decide) ready253 (by decide +kernel) (by decide +kernel)
private def r254 : Rule 8 := ⟨1,36344967696,6,6636321,1,6,[⟨(1,2),581519485200⟩,⟨(1,3),581519511840⟩,⟨(1,4),580732096800⟩,⟨(1,5),581486088480⟩,⟨(1,6),580698673440⟩,⟨(2,3),581519512080⟩,⟨(2,4),580732097040⟩,⟨(2,5),581486088720⟩,⟨(2,6),580698673680⟩,⟨(3,4),581519880720⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩],[⟨[⟨(3,5),36344967696,3,5⟩,⟨(4,6),36344967696,4,6⟩],[⟨(3,5),(4,6),2,9305656472080⟩]⟩,⟨[⟨(3,6),36344967696,3,6⟩],[]⟩]⟩
private theorem ready254 : r254.valid (C28ChordBounds.chord 1329238137067089541548712489308651526)=true :=
  C28LongCover.complete r254 (C28ChordBounds.chord 1329238137067089541548712489308651526) (by decide +kernel) (C28LongCover.check_sound r254 (by decide +kernel))
theorem value254 : Target.{u} 8 21 4 1329238137067089541548712489308651526 1329258419940924249798075435213128166 :=
  C24LongNumeric.leaf r254 (by decide) (by decide) (by decide) ready254 (by decide +kernel) (by decide +kernel)
private def r255 : Rule 8 := ⟨1,36344967696,5,414770,2,6,[⟨(2,3),581519512080⟩,⟨(2,4),581518529040⟩,⟨(2,6),580698673680⟩,⟨(3,4),581519880720⟩,⟨(4,5),581524795920⟩,⟨(4,6),581586727440⟩,⟨(5,6),581587710480⟩],[⟨[⟨(2,5),36344967696,2,5⟩,⟨(3,6),36344967696,3,6⟩],[⟨(2,5),(3,6),2,9305638408720⟩]⟩,⟨[⟨(3,5),36344967696,3,5⟩],[]⟩]⟩
private theorem ready255 : r255.valid (C28ChordBounds.chord 1329238137067089541539705290053910530)=true :=
  C28LongCover.complete r255 (C28ChordBounds.chord 1329238137067089541539705290053910530) (by decide +kernel) (C28LongCover.check_sound r255 (by decide +kernel))
theorem value255 : Target.{u} 8 21 4 1329238137067089541539705290053910530 1329238137531317056361796534981624290 :=
  C24LongNumeric.leaf r255 (by decide) (by decide) (by decide) ready255 (by decide +kernel) (by decide +kernel)
private def r257 : Rule 8 := ⟨1,36344967696,5,410401,1,6,[⟨(1,2),581519485200⟩,⟨(1,3),581519511840⟩,⟨(1,4),581518528800⟩,⟨(1,6),580698673440⟩,⟨(2,3),581519512080⟩,⟨(2,4),581518529040⟩,⟨(2,6),580698673680⟩,⟨(3,4),581519880720⟩,⟨(4,6),581586727440⟩],[⟨[⟨(3,6),36344967696,3,6⟩],[]⟩]⟩
private theorem ready257 : r257.valid (C28ChordBounds.chord 1329238137067089541539705290053910534)=true :=
  C28LongCover.complete r257 (C28ChordBounds.chord 1329238137067089541539705290053910534) (by decide +kernel) (C28LongCover.check_sound r257 (by decide +kernel))
theorem value257 : Target.{u} 8 21 4 1329238137067089541539705290053910534 1329238137531317056361796534982672870 :=
  C24LongNumeric.leaf r257 (by decide) (by decide) (by decide) ready257 (by decide +kernel) (by decide +kernel)
theorem value731 : Target.{u} 8 21 4 1329238137067089541539705290053910542 1329238137531319417545037969795842542 :=
  C24LongNumeric.leaf r257 (by decide) (by decide) (by decide) ready257 (by decide +kernel) (by decide +kernel)
private def r259 : Rule 8 := ⟨2,36344967696,9,36344967696,0,8,[⟨(0,1),581519483280⟩,⟨(1,2),581519485200⟩,⟨(2,3),581519512080⟩,⟨(2,4),581518529040⟩,⟨(2,5),581501817360⟩,⟨(2,6),580714402320⟩,⟨(3,4),581519880720⟩,⟨(3,5),581504152080⟩,⟨(4,5),581524795920⟩,⟨(4,6),581586727440⟩,⟨(4,7),582310244880⟩,⟨(4,8),589574910480⟩,⟨(5,6),581587710480⟩,⟨(5,7),582326956560⟩,⟨(5,8),589826568720⟩,⟨(6,7),582342685200⟩,⟨(7,8),590395748880⟩],[⟨[⟨(0,2),36344967696,0,2⟩,⟨(1,3),36344967696,1,3⟩],[⟨(0,2),(1,3),2,9304312255120⟩]⟩,⟨[⟨(0,3),36344967696,0,3⟩],[]⟩,⟨[⟨(6,8),36344967696,6,8⟩],[]⟩]⟩
private theorem ready259 : r259.valid (C28ChordBounds.chord 1329238137067090722131326007465213954)=true :=
  C28LongCover.complete r259 (C28ChordBounds.chord 1329238137067090722131326007465213954) (by decide +kernel) (C28LongCover.check_sound r259 (by decide +kernel))
theorem value259 : Target.{u} 8 21 4 1329238137067090722131326007465213954 1329238137531320598136658137443992038 :=
  C24LongNumeric.leaf r259 (by decide) (by decide) (by decide) ready259 (by decide +kernel) (by decide +kernel)
private def r260 : Rule 8 := ⟨1,36344967696,6,5517840,0,5,[⟨(0,1),581519483280⟩,⟨(0,4),554645738640⟩,⟨(0,5),554645734800⟩,⟨(1,2),581519485200⟩,⟨(2,3),581519512080⟩,⟨(2,4),581518529040⟩,⟨(2,5),581501817360⟩,⟨(3,4),581519880720⟩,⟨(3,5),581504152080⟩,⟨(4,5),581524795920⟩],[⟨[⟨(0,2),36344967696,0,2⟩,⟨(1,3),36344967696,1,3⟩],[⟨(0,2),(1,3),2,9304312255120⟩]⟩,⟨[⟨(0,3),36344967696,0,3⟩,⟨(1,4),36344967696,1,4⟩],[⟨(0,3),(1,4),2,9304319009680⟩]⟩,⟨[⟨(1,5),36343984656,1,4⟩],[]⟩]⟩
private theorem ready260 : r260.valid (C28ChordBounds.chord 1329238137067090722131326007481991170)=true :=
  C28LongCover.complete r260 (C28ChordBounds.chord 1329238137067090722131326007481991170) (by decide +kernel) (C28LongCover.check_sound r260 (by decide +kernel))
theorem value260 : Target.{u} 8 21 4 1329238137067090722131326007481991170 1329238137531320598136658137460769254 :=
  C24LongNumeric.leaf r260 (by decide) (by decide) (by decide) ready260 (by decide +kernel) (by decide +kernel)
private def r261 : Rule 8 := ⟨1,36344967696,5,414753,1,6,[⟨(1,2),581519485200⟩,⟨(1,4),580413442320⟩,⟨(1,5),580412397840⟩,⟨(1,6),580413319440⟩,⟨(2,4),581518529040⟩,⟨(2,5),581501817360⟩,⟨(2,6),580714402320⟩,⟨(4,5),581524795920⟩,⟨(4,6),581586727440⟩,⟨(5,6),581587710480⟩],[]⟩
private theorem ready261 : r261.valid (C28ChordBounds.chord 1329238137067090722131326557221027842)=true :=
  C28LongCover.complete r261 (C28ChordBounds.chord 1329238137067090722131326557221027842) (by decide +kernel) (C28LongCover.check_sound r261 (by decide +kernel))
theorem value261 : Target.{u} 8 21 4 1329238137067090722131326557221027842 1329238137531320598136658687216583142 :=
  C24LongNumeric.leaf r261 (by decide) (by decide) (by decide) ready261 (by decide +kernel) (by decide +kernel)
private def r262 : Rule 8 := ⟨1,36344967696,5,484674,2,7,[⟨(2,4),581518529040⟩,⟨(2,5),577459556880⟩,⟨(2,6),580698673680⟩,⟨(2,7),576938545680⟩,⟨(4,5),581524795920⟩,⟨(4,6),581586727440⟩,⟨(4,7),577560195600⟩,⟨(5,6),581587710480⟩,⟨(5,7),577561178640⟩,⟨(6,7),582342685200⟩],[]⟩
private theorem ready262 : r262.valid (C28ChordBounds.chord 1329258419476693193210129237305196546)=true :=
  C28LongCover.complete r262 (C28ChordBounds.chord 1329258419476693193210129237305196546) (by decide +kernel) (C28LongCover.check_sound r262 (by decide +kernel))
theorem value262 : Target.{u} 8 21 4 1329258419476693193210129237305196546 1329258419940924249807082084712055270 :=
  C24LongNumeric.leaf r262 (by decide) (by decide) (by decide) ready262 (by decide +kernel) (by decide +kernel)
theorem value732 : Target.{u} 8 21 4 1329258419476693193210129237305196554 1329258419940923069215461917047128558 :=
  C24LongNumeric.leaf r262 (by decide) (by decide) (by decide) ready262 (by decide +kernel) (by decide +kernel)
private def r263 : Rule 8 := ⟨1,36344967696,5,414753,1,6,[⟨(1,2),581519485200⟩,⟨(1,4),577441712400⟩,⟨(1,5),577441650960⟩,⟨(1,6),580412336400⟩,⟨(2,4),581518529040⟩,⟨(2,5),577459556880⟩,⟨(2,6),580698673680⟩,⟨(4,5),581524795920⟩,⟨(4,6),581586727440⟩,⟨(5,6),581587710480⟩],[]⟩
private theorem ready263 : r263.valid (C28ChordBounds.chord 1329258419476693193210129787061010434)=true :=
  C28LongCover.complete r263 (C28ChordBounds.chord 1329258419476693193210129787061010434) (by decide +kernel) (C28LongCover.check_sound r263 (by decide +kernel))
theorem value263 : Target.{u} 8 21 4 1329258419476693193210129787061010434 1329258419940924249807082634467869158 :=
  C24LongNumeric.leaf r263 (by decide) (by decide) (by decide) ready263 (by decide +kernel) (by decide +kernel)
private def r264 : Rule 8 := ⟨1,36344967696,5,414770,2,6,[⟨(2,3),581519512080⟩,⟨(2,6),580698673680⟩,⟨(3,4),581519880720⟩,⟨(3,5),581524734480⟩,⟨(3,6),580783522320⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩],[⟨[⟨(2,4),36344967696,2,4⟩],[]⟩,⟨[⟨(2,5),36344967696,2,5⟩,⟨(4,6),36344967696,4,6⟩],[⟨(2,5),(4,6),2,9291262431760⟩]⟩]⟩
private theorem ready264 : r264.valid (C28ChordBounds.chord 1329238137067089541530698159518646274)=true :=
  C28LongCover.complete r264 (C28ChordBounds.chord 1329238137067089541530698159518646274) (by decide +kernel) (C28LongCover.check_sound r264 (by decide +kernel))
theorem value264 : Target.{u} 8 21 4 1329238137067089541530698159518646274 1329258419786180564277766754137801190 :=
  C24LongNumeric.leaf r264 (by decide) (by decide) (by decide) ready264 (by decide +kernel) (by decide +kernel)
private def r265 : Rule 8 := ⟨1,36344967696,5,550211,3,8,[⟨(3,4),581519880720⟩,⟨(3,5),581524734480⟩,⟨(3,6),581273076240⟩,⟨(3,8),589339902480⟩,⟨(4,5),581524795920⟩,⟨(4,6),581273137680⟩,⟨(4,8),589574910480⟩,⟨(5,6),581587710480⟩,⟨(5,8),589860913680⟩,⟨(6,8),590144090640⟩],[]⟩
private theorem ready265 : r265.valid (C28ChordBounds.chord 1329238137221832046441370693881036802)=true :=
  C28LongCover.complete r265 (C28ChordBounds.chord 1329238137221832046441370693881036802) (by decide +kernel) (C28LongCover.check_sound r265 (by decide +kernel))
theorem value265 : Target.{u} 8 21 4 1329238137221832046441370693881036802 1329258419940923069188439288500191718 :=
  C24LongNumeric.leaf r265 (by decide) (by decide) (by decide) ready265 (by decide +kernel) (by decide +kernel)
private def r266 : Rule 8 := ⟨1,36344967696,5,414769,1,6,[⟨(1,3),581519423760⟩,⟨(1,4),559275133200⟩,⟨(1,5),559477578000⟩,⟨(1,6),580663994640⟩,⟨(3,4),581519880720⟩,⟨(3,5),581524734480⟩,⟨(3,6),580783522320⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩],[⟨[⟨(4,6),36344967696,4,6⟩],[]⟩]⟩
private theorem ready266 : r266.valid (C28ChordBounds.chord 1329238137067089541530699259030274050)=true :=
  C28LongCover.complete r266 (C28ChordBounds.chord 1329238137067089541530699259030274050) (by decide +kernel) (C28LongCover.check_sound r266 (by decide +kernel))
theorem value266 : Target.{u} 8 21 4 1329238137067089541530699259030274050 1329258419940923069188440388011819494 :=
  C24LongNumeric.leaf r266 (by decide) (by decide) (by decide) ready266 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC24Long8
