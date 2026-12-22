module
public meta import Lean.PrivateName
import all C28Long8Cache4
import all C28Long8Cache5
import all C26LongNumeric
import all C28LongCover

namespace Erdos556External.TeamC26Long8
open C28LongRuleData C26LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

macro "C26Long8Cache4Imported%" moduleName:ident declaration:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore moduleName.getId.eraseMacroScopes
    declaration.getId.eraseMacroScopes))

private theorem qRoof : 8≤9 := by decide

private def r193 : Rule 8 := ⟨1,36344967696,6,6636321,1,6,[⟨(1,2),581519485200⟩,⟨(1,3),568386009360⟩,⟨(1,5),567782299920⟩,⟨(1,6),580412336400⟩,⟨(2,3),581519512080⟩,⟨(2,4),581518529040⟩,⟨(3,4),581519880720⟩,⟨(3,5),567897649680⟩,⟨(3,6),568338051600⟩,⟨(4,5),581524795920⟩,⟨(4,6),581586727440⟩,⟨(5,6),581587710480⟩],[⟨[⟨(1,4),36344967696,1,4⟩,⟨(2,5),36344967696,2,5⟩],[⟨(1,4),(2,5),2,9304411425040⟩]⟩,⟨[⟨(2,6),35489477136,2,4⟩],[]⟩]⟩
private theorem ready193 : r193.valid (C28ChordBounds.chord 1329238137067094263870159912435974146)=true :=
  C28LongCover.complete r193 (C28ChordBounds.chord 1329238137067094263870159912435974146) (by decide +kernel) (C28LongCover.check_sound r193 (by decide +kernel))
theorem value193 : Target.{u} 8 1329238137067094263870159912435974146 1329258419786184106043622944067551726 :=
  C26LongNumeric.leaf r193 (by decide) (by decide) ready193 (by decide +kernel) (by decide +kernel)
private abbrev r194 : Rule 8 :=
  C26Long8Cache4Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.r181
private theorem ready194 : r194.valid (C28ChordBounds.chord 1329238137067094263870159362684354562)=true :=
  C26Long8Cache4Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.ready181
theorem value194 : Target.{u} 8 1329238137067094263870159362684354562 1329258419786184106043622944071746030 :=
  C26LongNumeric.leaf r194 (by decide) (by decide) ready194 (by decide +kernel) (by decide +kernel)
private def r195 : Rule 8 := ⟨1,36344967696,6,7754802,2,7,[⟨(2,3),581519512080⟩,⟨(2,4),581518529040⟩,⟨(2,6),567832646160⟩,⟨(2,7),567831663120⟩,⟨(3,4),581519880720⟩,⟨(3,6),568402194960⟩,⟨(3,7),568386466320⟩,⟨(4,5),581524795920⟩,⟨(4,6),581273137680⟩,⟨(4,7),569475674640⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩],[⟨[⟨(2,5),36344967696,2,5⟩],[]⟩,⟨[⟨(3,5),36344967696,3,5⟩],[]⟩,⟨[⟨(5,7),36344967696,5,7⟩],[]⟩]⟩
private theorem ready195 : r195.valid (C28ChordBounds.chord 1329238137221836768780831897042550786)=true :=
  C28LongCover.complete r195 (C28ChordBounds.chord 1329238137221836768780831897042550786) (by decide +kernel) (C28LongCover.check_sound r195 (by decide +kernel))
theorem value195 : Target.{u} 8 1329238137221836768780831897042550786 1329258419940926610954295478434136558 :=
  C26LongNumeric.leaf r195 (by decide) (by decide) ready195 (by decide +kernel) (by decide +kernel)
private abbrev r196 : Rule 8 :=
  C26Long8Cache4Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.r180
private theorem ready196 : r196.valid (C28ChordBounds.chord 1329238137067096625053400797502767106)=true :=
  C26Long8Cache4Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.ready180
theorem value196 : Target.{u} 8 1329238137067096625053400797502767106 1329258419940928972137536913256743406 :=
  C26LongNumeric.leaf r196 (by decide) (by decide) ready196 (by decide +kernel) (by decide +kernel)
private abbrev r197 : Rule 8 :=
  C26Long8Cache4Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.r182
private theorem ready197 : r197.valid (C28ChordBounds.chord 1329238137067089541530698090799169538)=true :=
  C26Long8Cache4Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.ready182
theorem value197 : Target.{u} 8 1329238137067089541530698090799169538 1329238137067089541611764602101301742 :=
  C26LongNumeric.leaf r197 (by decide) (by decide) ready197 (by decide +kernel) (by decide +kernel)
private abbrev r198 : Rule 8 :=
  C26Long8Cache4Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.r183
private theorem ready198 : r198.valid (C28ChordBounds.chord 1329238137067089541530698090807558146)=true :=
  C26Long8Cache4Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.ready183
theorem value198 : Target.{u} 8 1329238137067089541530698090807558146 1329238137067089541611764602109690350 :=
  C26LongNumeric.leaf r198 (by decide) (by decide) ready198 (by decide +kernel) (by decide +kernel)
private def r199 : Rule 8 := ⟨1,36344967696,5,554580,4,8,[⟨(4,5),581524795920⟩,⟨(4,7),582309261840⟩,⟨(4,8),589574910480⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩,⟨(7,8),590395748880⟩],[⟨[⟨(4,6),36344967696,4,6⟩,⟨(5,7),36344967696,5,7⟩,⟨(5,8),36344967696,5,8⟩],[⟨(4,6),(5,7),2,9321531585040⟩,⟨(4,6),(5,8),2,9505994125840⟩,⟨(5,7),(5,8),1,594206405136⟩]⟩,⟨[⟨(6,8),36344967696,6,8⟩],[]⟩]⟩
private theorem ready199 : r199.valid (C28ChordBounds.chord 1329238137067089541548712489308651522)=true :=
  C28LongCover.complete r199 (C28ChordBounds.chord 1329238137067089541548712489308651522) (by decide +kernel) (C28LongCover.check_sound r199 (by decide +kernel))
theorem value199 : Target.{u} 8 1329238137067089541548712489308651522 1329238137067089541629779000619172334 :=
  C26LongNumeric.leaf r199 (by decide) (by decide) ready199 (by decide +kernel) (by decide +kernel)
private abbrev r200 : Rule 8 :=
  C26Long8Cache4Imported% C28Long8Cache5 Erdos556External.TeamC28Long8.r187
private theorem ready200 : r200.valid (C28ChordBounds.chord 1329238137067089541530698228238123010)=true :=
  C26Long8Cache4Imported% C28Long8Cache5 Erdos556External.TeamC28Long8.ready187
theorem value200 : Target.{u} 8 1329238137067089541530698228238123010 1329238137067089541629779138058125806 :=
  C26LongNumeric.leaf r200 (by decide) (by decide) ready200 (by decide +kernel) (by decide +kernel)
private abbrev r201 : Rule 8 :=
  C26Long8Cache4Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.r185
private theorem ready201 : r201.valid (C28ChordBounds.chord 1329238137067090722122318808210472962)=true :=
  C26Long8Cache4Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.ready185
theorem value201 : Target.{u} 8 1329238137067090722122318808210472962 1329238137067090722221399305713615310 :=
  C26LongNumeric.leaf r201 (by decide) (by decide) ready201 (by decide +kernel) (by decide +kernel)
private def r202 : Rule 8 := ⟨1,36344967696,6,6636321,1,6,[⟨(1,2),581519485200⟩,⟨(1,5),580412397840⟩,⟨(1,6),580412336400⟩,⟨(2,3),581519512080⟩,⟨(2,5),580699656720⟩,⟨(2,6),580698673680⟩,⟨(3,4),581519880720⟩,⟨(3,5),581504152080⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩],[⟨[⟨(1,3),36344967696,1,3⟩,⟨(2,4),36344967696,2,4⟩],[⟨(1,3),(2,4),2,9304319080720⟩]⟩,⟨[⟨(1,4),36344967696,1,4⟩,⟨(3,6),36344967696,3,6⟩],[⟨(1,4),(3,6),2,9286699010320⟩]⟩,⟨[⟨(4,6),36344967696,4,6⟩],[]⟩]⟩
private theorem ready202 : r202.valid (C28ChordBounds.chord 1329238137067090722122319357966286850)=true :=
  C28LongCover.complete r202 (C28ChordBounds.chord 1329238137067090722122319357966286850) (by decide +kernel) (C28LongCover.check_sound r202 (by decide +kernel))
theorem value202 : Target.{u} 8 1329238137067090722122319357966286850 1329238137067090722221399855469429198 :=
  C26LongNumeric.leaf r202 (by decide) (by decide) ready202 (by decide +kernel) (by decide +kernel)
private def r203 : Rule 8 := ⟨1,36344967696,6,6636321,1,6,[⟨(1,2),581519485200⟩,⟨(1,4),580661102160⟩,⟨(1,5),581501589840⟩,⟨(1,6),581583385680⟩,⟨(2,3),581519512080⟩,⟨(2,5),580699656720⟩,⟨(2,6),580698673680⟩,⟨(3,4),581519880720⟩,⟨(3,5),581504152080⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩],[⟨[⟨(1,3),36344967696,1,3⟩,⟨(2,4),36344967696,2,4⟩],[⟨(1,3),(2,4),2,9304319080720⟩]⟩,⟨[⟨(3,6),36344967696,3,6⟩],[]⟩,⟨[⟨(4,6),36344967696,4,6⟩],[]⟩]⟩
private theorem ready203 : r203.valid (C28ChordBounds.chord 1329238137067090722122318808210472994)=true :=
  C28LongCover.complete r203 (C28ChordBounds.chord 1329238137067090722122318808210472994) (by decide +kernel) (C28LongCover.check_sound r203 (by decide +kernel))
theorem value203 : Target.{u} 8 1329238137067090722122318808210472994 1329238137067090722221399855469429230 :=
  C26LongNumeric.leaf r203 (by decide) (by decide) ready203 (by decide +kernel) (by decide +kernel)
private abbrev r204 : Rule 8 :=
  C26Long8Cache4Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.r184
private theorem ready204 : r204.valid (C28ChordBounds.chord 1329238137221832046441370625161560066)=true :=
  C26Long8Cache4Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.ready184
theorem value204 : Target.{u} 8 1329238137221832046441370625161560066 1329238137221832046540451672416321966 :=
  C26LongNumeric.leaf r204 (by decide) (by decide) ready204 (by decide +kernel) (by decide +kernel)
private def r205 : Rule 8 := ⟨1,36344967696,5,554561,1,8,[⟨(1,4),580661101920⟩,⟨(1,6),581233154400⟩,⟨(1,7),582255592800⟩,⟨(1,8),588715939680⟩,⟨(4,6),581273137680⟩,⟨(4,8),589574910480⟩,⟨(6,7),582342685200⟩,⟨(6,8),590144090640⟩,⟨(7,8),590395748880⟩],[⟨[⟨(4,7),36344967696,4,7⟩],[]⟩]⟩
private theorem ready205 : r205.valid (C28ChordBounds.chord 1329238137221832046441370625161560130)=true :=
  C28LongCover.complete r205 (C28ChordBounds.chord 1329238137221832046441370625161560130) (by decide +kernel) (C28LongCover.check_sound r205 (by decide +kernel))
theorem value205 : Target.{u} 8 1329238137221832046441370625161560130 1329238137221832046540451672416322030 :=
  C26LongNumeric.leaf r205 (by decide) (by decide) ready205 (by decide +kernel) (by decide +kernel)
private abbrev r206 : Rule 8 :=
  C26Long8Cache4Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.r186
private theorem ready206 : r206.valid (C28ChordBounds.chord 1329238137221833227032991342572863490)=true :=
  C26Long8Cache4Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.ready186
theorem value206 : Target.{u} 8 1329238137221833227032991342572863490 1329238137221833227132072389827625454 :=
  C26LongNumeric.leaf r206 (by decide) (by decide) ready206 (by decide +kernel) (by decide +kernel)
private def r207 : Rule 8 := ⟨1,36344967696,6,6636320,0,6,[⟨(0,2),580698641040⟩,⟨(0,4),581264618640⟩,⟨(0,5),581450286480⟩,⟨(0,6),581233153680⟩,⟨(2,3),581519512080⟩,⟨(2,4),580669167120⟩,⟨(2,6),580698673680⟩,⟨(3,4),581519880720⟩,⟨(4,5),581524795920⟩,⟨(4,6),581273137680⟩,⟨(5,6),581587710480⟩],[⟨[⟨(0,3),36344967696,0,3⟩,⟨(2,5),36344967696,2,5⟩],[⟨(0,3),(2,5),2,9303211983760⟩]⟩,⟨[⟨(3,5),36344967696,3,5⟩],[]⟩,⟨[⟨(3,6),36344967696,3,6⟩],[]⟩]⟩
private theorem ready207 : r207.valid (C28ChordBounds.chord 1329238137221832046441370625165754370)=true :=
  C28LongCover.complete r207 (C28ChordBounds.chord 1329238137221832046441370625165754370) (by decide +kernel) (C28LongCover.check_sound r207 (by decide +kernel))
theorem value207 : Target.{u} 8 1329238137221832046441370625165754370 1329238137221833227132072389831819758 :=
  C26LongNumeric.leaf r207 (by decide) (by decide) ready207 (by decide +kernel) (by decide +kernel)
private abbrev r208 : Rule 8 :=
  C26Long8Cache4Imported% C28Long8Cache5 Erdos556External.TeamC28Long8.r190
private theorem ready208 : r208.valid (C28ChordBounds.chord 1329238137067091902713939525621776386)=true :=
  C26Long8Cache4Imported% C28Long8Cache5 Erdos556External.TeamC28Long8.ready190
theorem value208 : Target.{u} 8 1329238137067091902713939525621776386 1329238137221835588297298189173391854 :=
  C26LongNumeric.leaf r208 (by decide) (by decide) ready208 (by decide +kernel) (by decide +kernel)
private abbrev r209 : Rule 8 :=
  C26Long8Cache4Imported% C28Long8Cache5 Erdos556External.TeamC28Long8.r192
private theorem ready209 : r209.valid (C28ChordBounds.chord 1329238137067091902713939663060729858)=true :=
  C26Long8Cache4Imported% C28Long8Cache5 Erdos556External.TeamC28Long8.ready192
theorem value209 : Target.{u} 8 1329238137067091902713939663060729858 1329238137221835588297298326612345326 :=
  C26LongNumeric.leaf r209 (by decide) (by decide) ready209 (by decide +kernel) (by decide +kernel)
private def r210 : Rule 8 := ⟨1,36344967696,5,554580,4,8,[⟨(4,5),581524795920⟩,⟨(4,7),582309261840⟩,⟨(4,8),589574910480⟩,⟨(5,6),581587710480⟩,⟨(5,8),589860975120⟩,⟨(6,7),582342685200⟩,⟨(6,8),590109684240⟩,⟨(7,8),590395748880⟩],[⟨[⟨(4,6),36344967696,4,6⟩,⟨(5,7),36344967696,5,7⟩],[⟨(4,6),(5,7),2,9321531585040⟩]⟩]⟩
private theorem ready210 : r210.valid (C28ChordBounds.chord 1329238137067091902731953924131258370)=true :=
  C28LongCover.complete r210 (C28ChordBounds.chord 1329238137067091902731953924131258370) (by decide +kernel) (C28LongCover.check_sound r210 (by decide +kernel))
theorem value210 : Target.{u} 8 1329238137067091902731953924131258370 1329238137221835588315312725121827310 :=
  C26LongNumeric.leaf r210 (by decide) (by decide) ready210 (by decide +kernel) (by decide +kernel)
private def r211 : Rule 8 := ⟨1,36344967696,6,6636320,0,6,[⟨(0,4),554645738640⟩,⟨(0,5),554642662800⟩,⟨(0,6),554645608080⟩,⟨(2,3),581519512080⟩,⟨(2,6),580698673680⟩,⟨(3,4),581519880720⟩,⟨(3,6),580985106960⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩],[⟨[⟨(0,2),36344967696,0,2⟩],[]⟩,⟨[⟨(0,3),36344967696,0,3⟩,⟨(2,4),36344967696,2,4⟩],[⟨(0,3),(2,4),2,8876159562640⟩]⟩,⟨[⟨(2,5),36344967696,2,5⟩,⟨(3,5),36344967696,3,5⟩,⟨(4,6),36344967696,4,6⟩],[⟨(2,5),(3,5),1,580955509264⟩,⟨(2,5),(4,6),2,9291262431760⟩,⟨(3,5),(4,6),2,9305656472080⟩]⟩]⟩
private theorem ready211 : r211.valid (C28ChordBounds.chord 1329238137067091902713939525638553602)=true :=
  C28LongCover.complete r211 (C28ChordBounds.chord 1329238137067091902713939525638553602) (by decide +kernel) (C28LongCover.check_sound r211 (by decide +kernel))
theorem value211 : Target.{u} 8 1329238137067091902713939525638553602 1329238137221835588315312725138604526 :=
  C26LongNumeric.leaf r211 (by decide) (by decide) ready211 (by decide +kernel) (by decide +kernel)
private abbrev r212 : Rule 8 :=
  C26Long8Cache4Imported% C28Long8Cache5 Erdos556External.TeamC28Long8.r193
private theorem ready212 : r212.valid (C28ChordBounds.chord 1329238137067091902713940625133404162)=true :=
  C26Long8Cache4Imported% C28Long8Cache5 Erdos556External.TeamC28Long8.ready193
theorem value212 : Target.{u} 8 1329238137067091902713940625133404162 1329238137221835588315313824650232302 :=
  C26LongNumeric.leaf r212 (by decide) (by decide) ready212 (by decide +kernel) (by decide +kernel)
private abbrev r213 : Rule 8 :=
  C26Long8Cache4Imported% C28Long8Cache5 Erdos556External.TeamC28Long8.r194
private theorem ready213 : r213.valid (C28ChordBounds.chord 1329238137067091902713939525625970690)=true :=
  C26Long8Cache4Imported% C28Long8Cache5 Erdos556External.TeamC28Long8.ready194
theorem value213 : Target.{u} 8 1329238137067091902713939525625970690 1329238137221835588315313824654426606 :=
  C26LongNumeric.leaf r213 (by decide) (by decide) ready213 (by decide +kernel) (by decide +kernel)
private abbrev r214 : Rule 8 :=
  C26Long8Cache4Imported% C28Long8Cache5 Erdos556External.TeamC28Long8.r195
private theorem ready214 : r214.valid (C28ChordBounds.chord 1329258419476693193201122038050455554)=true :=
  C26Long8Cache4Imported% C28Long8Cache5 Erdos556External.TeamC28Long8.ready195
theorem value214 : Target.{u} 8 1329258419476693193201122038050455554 1329258419476694373873809266771231210 :=
  C26LongNumeric.leaf r214 (by decide) (by decide) ready214 (by decide +kernel) (by decide +kernel)
private def r215 : Rule 8 := ⟨1,36344967696,5,344865,1,5,[⟨(1,2),581519485200⟩,⟨(1,3),581519511840⟩,⟨(1,5),577459556640⟩,⟨(2,3),581519512080⟩,⟨(2,5),577459556880⟩,⟨(3,4),581519880720⟩,⟨(4,5),581524795920⟩],[⟨[⟨(1,4),36344967696,1,4⟩,⟨(2,4),36344967696,2,4⟩,⟨(3,5),36344967696,3,5⟩],[⟨(1,4),(2,4),1,577457768720⟩,⟨(1,4),(3,5),2,9304412557600⟩,⟨(2,4),(3,5),2,9304412557840⟩]⟩]⟩
private theorem ready215 : r215.valid (C28ChordBounds.chord 1329258419476693193201122038050455558)=true :=
  C28LongCover.complete r215 (C28ChordBounds.chord 1329258419476693193201122038050455558) (by decide +kernel) (C28LongCover.check_sound r215 (by decide +kernel))
theorem value215 : Target.{u} 8 1329258419476693193201122038050455558 1329258419476694373873809266771231214 :=
  C26LongNumeric.leaf r215 (by decide) (by decide) ready215 (by decide +kernel) (by decide +kernel)
private def r216 : Rule 8 := ⟨1,36344967696,5,484674,2,7,[⟨(2,4),580732097040⟩,⟨(2,5),581486088720⟩,⟨(2,6),580698673680⟩,⟨(2,7),576938545680⟩,⟨(4,5),581524795920⟩,⟨(4,7),582309261840⟩,⟨(5,6),581587710480⟩,⟨(5,7),577561178640⟩,⟨(6,7),582342685200⟩],[⟨[⟨(4,6),36344967696,4,6⟩],[]⟩]⟩
private theorem ready216 : r216.valid (C28ChordBounds.chord 1329258419476693193219136436559937538)=true :=
  C28LongCover.complete r216 (C28ChordBounds.chord 1329258419476693193219136436559937538) (by decide +kernel) (C28LongCover.check_sound r216 (by decide +kernel))
theorem value216 : Target.{u} 8 1329258419476693193219136436559937538 1329258419476694373891823665280713198 :=
  C26LongNumeric.leaf r216 (by decide) (by decide) ready216 (by decide +kernel) (by decide +kernel)
private abbrev r217 : Rule 8 :=
  C26Long8Cache4Imported% C28Long8Cache5 Erdos556External.TeamC28Long8.r198
private theorem ready217 : r217.valid (C28ChordBounds.chord 1329258419476693193201122175489409026)=true :=
  C26Long8Cache4Imported% C28Long8Cache5 Erdos556External.TeamC28Long8.ready198
theorem value217 : Target.{u} 8 1329258419476693193201122175489409026 1329258419476694373891823802719666670 :=
  C26LongNumeric.leaf r217 (by decide) (by decide) ready217 (by decide +kernel) (by decide +kernel)
private def r218 : Rule 8 := ⟨1,36344967696,6,8873282,2,8,[⟨(2,5),577459556880⟩,⟨(2,6),580698673680⟩,⟨(2,7),576938545680⟩,⟨(2,8),589005476880⟩,⟨(4,5),581524795920⟩,⟨(4,7),576944812560⟩,⟨(4,8),589574910480⟩,⟨(5,6),581587710480⟩,⟨(5,7),577561178640⟩,⟨(6,7),582342685200⟩,⟨(7,8),590395748880⟩],[⟨[⟨(2,4),36344967696,2,4⟩,⟨(5,8),36344967696,5,8⟩],[⟨(2,4),(5,8),2,9506494124560⟩]⟩,⟨[⟨(4,6),36344967696,4,6⟩],[]⟩,⟨[⟨(6,8),36344967696,6,8⟩],[]⟩]⟩
private theorem ready218 : r218.valid (C28ChordBounds.chord 1329258419476693193201122038051504130)=true :=
  C28LongCover.complete r218 (C28ChordBounds.chord 1329258419476693193201122038051504130) (by decide +kernel) (C28LongCover.check_sound r218 (by decide +kernel))
theorem value218 : Target.{u} 8 1329258419476693193201122038051504130 1329258419476694373891823802720715246 :=
  C26LongNumeric.leaf r218 (by decide) (by decide) ready218 (by decide +kernel) (by decide +kernel)
private def r219 : Rule 8 := ⟨1,36344967696,6,7754802,2,7,[⟨(2,3),581519512080⟩,⟨(2,4),576988680720⟩,⟨(2,5),577459556880⟩,⟨(2,6),580698673680⟩,⟨(2,7),576938545680⟩,⟨(3,4),581519880720⟩,⟨(4,5),581524795920⟩,⟨(4,6),581273137680⟩,⟨(4,7),576994947600⟩,⟨(5,6),581587710480⟩,⟨(5,7),577561178640⟩,⟨(6,7),582342685200⟩],[⟨[⟨(3,5),36344967696,3,5⟩],[]⟩,⟨[⟨(3,6),36344967696,3,6⟩],[]⟩,⟨[⟨(3,7),36093309456,3,6⟩],[]⟩]⟩
private theorem ready219 : r219.valid (C28ChordBounds.chord 1329258419631435698111794572412846082)=true :=
  C28LongCover.complete r219 (C28ChordBounds.chord 1329258419631435698111794572412846082) (by decide +kernel) (C28LongCover.check_sound r219 (by decide +kernel))
theorem value219 : Target.{u} 8 1329258419631435698111794572412846082 1329258419631436878802496337083105774 :=
  C26LongNumeric.leaf r219 (by decide) (by decide) ready219 (by decide +kernel) (by decide +kernel)
private abbrev r220 : Rule 8 :=
  C26Long8Cache4Imported% C28Long8Cache5 Erdos556External.TeamC28Long8.r200
private theorem ready220 : r220.valid (C28ChordBounds.chord 1329258419476695554384363472873062402)=true :=
  C26Long8Cache4Imported% C28Long8Cache5 Erdos556External.TeamC28Long8.ready200
theorem value220 : Target.{u} 8 1329258419476695554384363472873062402 1329258419631439239985737771905712622 :=
  C26LongNumeric.leaf r220 (by decide) (by decide) ready220 (by decide +kernel) (by decide +kernel)
private abbrev r221 : Rule 8 :=
  C26Long8Cache4Imported% C28Long8Cache5 Erdos556External.TeamC28Long8.r201
private theorem ready221 : r221.valid (C28ChordBounds.chord 1329238137376574551352043159523950594)=true :=
  C26Long8Cache4Imported% C28Long8Cache5 Erdos556External.TeamC28Long8.ready201
theorem value221 : Target.{u} 8 1329238137376574551352043159523950594 1329238137531317056361796122668958186 :=
  C26LongNumeric.leaf r221 (by decide) (by decide) ready221 (by decide +kernel) (by decide +kernel)
private abbrev r222 : Rule 8 :=
  C26Long8Cache4Imported% C28Long8Cache5 Erdos556External.TeamC28Long8.r202
private theorem ready222 : r222.valid (C28ChordBounds.chord 1329238137376574551352043159523950598)=true :=
  C26Long8Cache4Imported% C28Long8Cache5 Erdos556External.TeamC28Long8.ready202
theorem value222 : Target.{u} 8 1329238137376574551352043159523950598 1329238137531317056361796122668958190 :=
  C26LongNumeric.leaf r222 (by decide) (by decide) ready222 (by decide +kernel) (by decide +kernel)
private def r223 : Rule 8 := ⟨1,36344967696,5,410401,1,6,[⟨(1,2),581519485200⟩,⟨(1,4),572961016080⟩,⟨(1,6),580412336400⟩,⟨(2,3),581519512080⟩,⟨(2,4),572962148880⟩,⟨(2,6),580698673680⟩,⟨(3,4),581519880720⟩,⟨(3,6),572364583440⟩,⟨(4,6),572462150160⟩],[⟨[⟨(1,3),36344967696,1,3⟩],[]⟩]⟩
private theorem ready223 : r223.valid (C28ChordBounds.chord 1329238137376574551352043709279764482)=true :=
  C28LongCover.complete r223 (C28ChordBounds.chord 1329238137376574551352043709279764482) (by decide +kernel) (C28LongCover.check_sound r223 (by decide +kernel))
theorem value223 : Target.{u} 8 1329238137376574551352043709279764482 1329238137531317056361796672424772078 :=
  C26LongNumeric.leaf r223 (by decide) (by decide) ready223 (by decide +kernel) (by decide +kernel)
private abbrev r224 : Rule 8 :=
  C26Long8Cache4Imported% C28Long8Cache5 Erdos556External.TeamC28Long8.r204
private theorem ready224 : r224.valid (C28ChordBounds.chord 1329238137376576912535284594346557442)=true :=
  C26Long8Cache4Imported% C28Long8Cache5 Erdos556External.TeamC28Long8.ready204
theorem value224 : Target.{u} 8 1329238137376576912535284594346557442 1329238137531319417545038107247378926 :=
  C26LongNumeric.leaf r224 (by decide) (by decide) ready224 (by decide +kernel) (by decide +kernel)
private abbrev r225 : Rule 8 :=
  C26Long8Cache4Imported% C28Long8Cache5 Erdos556External.TeamC28Long8.r205
private theorem ready225 : r225.valid (C28ChordBounds.chord 1329258419786178203022467106775236610)=true :=
  C26Long8Cache4Imported% C28Long8Cache5 Erdos556External.TeamC28Long8.ready205
theorem value225 : Target.{u} 8 1329258419786178203022467106775236610 1329258419940923069215462054498664942 :=
  C26LongNumeric.leaf r225 (by decide) (by decide) ready225 (by decide +kernel) (by decide +kernel)
private abbrev r226 : Rule 8 :=
  C26Long8Cache4Imported% C28Long8Cache5 Erdos556External.TeamC28Long8.r206
private theorem ready226 : r226.valid (C28ChordBounds.chord 1329238137376574551352043159524999170)=true :=
  C26Long8Cache4Imported% C28Long8Cache5 Erdos556External.TeamC28Long8.ready206
theorem value226 : Target.{u} 8 1329238137376574551352043159524999170 1329258419940923069215462054499713518 :=
  C26LongNumeric.leaf r226 (by decide) (by decide) ready226 (by decide +kernel) (by decide +kernel)
private def r227 : Rule 8 := ⟨1,36344967696,6,7754802,2,7,[⟨(2,3),581519512080⟩,⟨(2,4),572962148880⟩,⟨(2,5),580699656720⟩,⟨(2,6),580698673680⟩,⟨(2,7),572912013840⟩,⟨(3,4),581519880720⟩,⟨(3,5),581504152080⟩,⟨(3,7),572412998160⟩,⟨(4,5),581524795920⟩,⟨(4,6),572462150160⟩,⟨(4,7),572968415760⟩,⟨(5,6),581587710480⟩,⟨(5,7),582326956560⟩,⟨(6,7),582342685200⟩],[⟨[⟨(3,6),36344967696,3,6⟩],[]⟩]⟩
private theorem ready227 : r227.valid (C28ChordBounds.chord 1329238137376575731943663876935254018)=true :=
  C28LongCover.complete r227 (C28ChordBounds.chord 1329238137376575731943663876935254018) (by decide +kernel) (C28LongCover.check_sound r227 (by decide +kernel))
theorem value227 : Target.{u} 8 1329238137376575731943663876935254018 1329258419940924249807082771911016942 :=
  C26LongNumeric.leaf r227 (by decide) (by decide) ready227 (by decide +kernel) (by decide +kernel)
private def r228 : Rule 8 := ⟨1,36344967696,6,8873283,3,8,[⟨(3,4),581519880720⟩,⟨(3,5),581524734480⟩,⟨(3,6),580783522320⟩,⟨(3,7),572968354320⟩,⟨(3,8),589339902480⟩,⟨(4,5),581524795920⟩,⟨(4,6),572462150160⟩,⟨(4,7),572968415760⟩,⟨(4,8),589574910480⟩,⟨(5,6),581587710480⟩,⟨(5,8),589860913680⟩,⟨(6,7),582342685200⟩,⟨(7,8),590395748880⟩],[⟨[⟨(5,7),36344967696,5,7⟩,⟨(6,8),36344967696,6,8⟩],[⟨(5,7),(6,8),2,9511093154320⟩]⟩]⟩
private theorem ready228 : r228.valid (C28ChordBounds.chord 1329238137376574551352043228243427330)=true :=
  C28LongCover.complete r228 (C28ChordBounds.chord 1329238137376574551352043228243427330) (by decide +kernel) (C28LongCover.check_sound r228 (by decide +kernel))
theorem value228 : Target.{u} 8 1329238137376574551352043228243427330 1329258419940924249807082840630493678 :=
  C26LongNumeric.leaf r228 (by decide) (by decide) ready228 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC26Long8
