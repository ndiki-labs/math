module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 61. -/
namespace Erdos556External.Even47ProfileData61

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<243 then
    if s<121 then
      if s<60 then
        if s<30 then
          if s<15 then
            if s<7 then
              if s<3 then
                if s<1 then
                  0
                else
                  0+1*(s-1)
              else
                if s<5 then
                  3+3*(s-3)
                else
                  10+5*(s-5)
            else
              if s<11 then
                if s<9 then
                  21+7*(s-7)
                else
                  36+9*(s-9)
              else
                if s<13 then
                  55+11*(s-11)
                else
                  78+13*(s-13)
          else
            if s<22 then
              if s<18 then
                if s<16 then
                  105
                else
                  120+16*(s-16)
              else
                if s<20 then
                  153+18*(s-18)
                else
                  190+20*(s-20)
            else
              if s<26 then
                if s<24 then
                  231+22*(s-22)
                else
                  276+24*(s-24)
              else
                if s<28 then
                  325+26*(s-26)
                else
                  378+28*(s-28)
        else
          if s<45 then
            if s<37 then
              if s<33 then
                if s<31 then
                  435
                else
                  465+31*(s-31)
              else
                if s<35 then
                  528+33*(s-33)
                else
                  595+35*(s-35)
            else
              if s<41 then
                if s<39 then
                  666+37*(s-37)
                else
                  741+39*(s-39)
              else
                if s<43 then
                  820+41*(s-41)
                else
                  903+43*(s-43)
          else
            if s<52 then
              if s<48 then
                if s<46 then
                  990
                else
                  1035+46*(s-46)
              else
                if s<50 then
                  1128+48*(s-48)
                else
                  1225+50*(s-50)
            else
              if s<56 then
                if s<54 then
                  1326+52*(s-52)
                else
                  1431+54*(s-54)
              else
                if s<58 then
                  1540+56*(s-56)
                else
                  1653+58*(s-58)
      else
        if s<90 then
          if s<75 then
            if s<67 then
              if s<63 then
                if s<61 then
                  1770
                else
                  1830+61*(s-61)
              else
                if s<65 then
                  1953+63*(s-63)
                else
                  2080+65*(s-65)
            else
              if s<71 then
                if s<69 then
                  2211+67*(s-67)
                else
                  2346+69*(s-69)
              else
                if s<73 then
                  2485+71*(s-71)
                else
                  2628+73*(s-73)
          else
            if s<82 then
              if s<78 then
                if s<76 then
                  2775
                else
                  2850+76*(s-76)
              else
                if s<80 then
                  3003+78*(s-78)
                else
                  3160+80*(s-80)
            else
              if s<86 then
                if s<84 then
                  3321+82*(s-82)
                else
                  3486+84*(s-84)
              else
                if s<88 then
                  3655+86*(s-86)
                else
                  3828+88*(s-88)
        else
          if s<105 then
            if s<97 then
              if s<93 then
                if s<91 then
                  4005
                else
                  4095+91*(s-91)
              else
                if s<95 then
                  4278+93*(s-93)
                else
                  4465+95*(s-95)
            else
              if s<101 then
                if s<99 then
                  4656+97*(s-97)
                else
                  4851+99*(s-99)
              else
                if s<103 then
                  5050+101*(s-101)
                else
                  5253+103*(s-103)
          else
            if s<113 then
              if s<109 then
                if s<107 then
                  5460+105*(s-105)
                else
                  5671+107*(s-107)
              else
                if s<111 then
                  5886+109*(s-109)
                else
                  6105+111*(s-111)
            else
              if s<117 then
                if s<115 then
                  6328+113*(s-113)
                else
                  6555+115*(s-115)
              else
                if s<119 then
                  6786+117*(s-117)
                else
                  7021+119*(s-119)
    else
      if s<182 then
        if s<151 then
          if s<136 then
            if s<128 then
              if s<124 then
                if s<122 then
                  7260
                else
                  7261+2*(s-122)
              else
                if s<126 then
                  7266+4*(s-124)
                else
                  7275+6*(s-126)
            else
              if s<132 then
                if s<130 then
                  7288+8*(s-128)
                else
                  7305+10*(s-130)
              else
                if s<134 then
                  7326+12*(s-132)
                else
                  7351+14*(s-134)
          else
            if s<143 then
              if s<139 then
                if s<137 then
                  7380
                else
                  7396+17*(s-137)
              else
                if s<141 then
                  7431+19*(s-139)
                else
                  7470+21*(s-141)
            else
              if s<147 then
                if s<145 then
                  7513+23*(s-143)
                else
                  7560+25*(s-145)
              else
                if s<149 then
                  7611+27*(s-147)
                else
                  7666+29*(s-149)
        else
          if s<166 then
            if s<158 then
              if s<154 then
                if s<152 then
                  7725
                else
                  7756+32*(s-152)
              else
                if s<156 then
                  7821+34*(s-154)
                else
                  7890+36*(s-156)
            else
              if s<162 then
                if s<160 then
                  7963+38*(s-158)
                else
                  8040+40*(s-160)
              else
                if s<164 then
                  8121+42*(s-162)
                else
                  8206+44*(s-164)
          else
            if s<174 then
              if s<170 then
                if s<168 then
                  8295+46*(s-166)
                else
                  8388+48*(s-168)
              else
                if s<172 then
                  8485+50*(s-170)
                else
                  8586+52*(s-172)
            else
              if s<178 then
                if s<176 then
                  8691+54*(s-174)
                else
                  8800+56*(s-176)
              else
                if s<180 then
                  8913+58*(s-178)
                else
                  9030+60*(s-180)
      else
        if s<212 then
          if s<197 then
            if s<189 then
              if s<185 then
                if s<183 then
                  9151
                else
                  9213+63*(s-183)
              else
                if s<187 then
                  9340+65*(s-185)
                else
                  9471+67*(s-187)
            else
              if s<193 then
                if s<191 then
                  9606+69*(s-189)
                else
                  9745+71*(s-191)
              else
                if s<195 then
                  9888+73*(s-193)
                else
                  10035+75*(s-195)
          else
            if s<204 then
              if s<200 then
                if s<198 then
                  10186
                else
                  10263+78*(s-198)
              else
                if s<202 then
                  10420+80*(s-200)
                else
                  10581+82*(s-202)
            else
              if s<208 then
                if s<206 then
                  10746+84*(s-204)
                else
                  10915+86*(s-206)
              else
                if s<210 then
                  11088+88*(s-208)
                else
                  11265+90*(s-210)
        else
          if s<227 then
            if s<219 then
              if s<215 then
                if s<213 then
                  11446
                else
                  11538+93*(s-213)
              else
                if s<217 then
                  11725+95*(s-215)
                else
                  11916+97*(s-217)
            else
              if s<223 then
                if s<221 then
                  12111+99*(s-219)
                else
                  12310+101*(s-221)
              else
                if s<225 then
                  12513+103*(s-223)
                else
                  12720+105*(s-225)
          else
            if s<235 then
              if s<231 then
                if s<229 then
                  12931+107*(s-227)
                else
                  13146+109*(s-229)
              else
                if s<233 then
                  13365+111*(s-231)
                else
                  13588+113*(s-233)
            else
              if s<239 then
                if s<237 then
                  13815+115*(s-235)
                else
                  14046+117*(s-237)
              else
                if s<241 then
                  14281+119*(s-239)
                else
                  14520+121*(s-241)
  else
    if s<364 then
      if s<303 then
        if s<273 then
          if s<258 then
            if s<250 then
              if s<246 then
                if s<244 then
                  14871
                else
                  14937+67*(s-244)
              else
                if s<248 then
                  15071+67*(s-246)
                else
                  15205+68*(s-248)
            else
              if s<254 then
                if s<252 then
                  15341+68*(s-250)
                else
                  15477+69*(s-252)
              else
                if s<256 then
                  15615+69*(s-254)
                else
                  15753+70*(s-256)
          else
            if s<265 then
              if s<261 then
                15893+70*(s-258)
              else
                16104+71*(s-261)
            else
              if s<269 then
                16389+72*(s-265)
              else
                16678+73*(s-269)
        else
          if s<288 then
            if s<280 then
              if s<276 then
                16971+74*(s-273)
              else
                17193+75*(s-276)
            else
              if s<284 then
                17493+76*(s-280)
              else
                17797+77*(s-284)
          else
            if s<295 then
              if s<291 then
                18105+78*(s-288)
              else
                if s<293 then
                  18339+78*(s-291)
                else
                  18496+79*(s-293)
            else
              if s<299 then
                if s<297 then
                  18654+79*(s-295)
                else
                  18813+80*(s-297)
              else
                if s<301 then
                  18973+80*(s-299)
                else
                  19134+81*(s-301)
      else
        if s<333 then
          if s<318 then
            if s<310 then
              if s<306 then
                if s<304 then
                  19296
                else
                  19377+82*(s-304)
              else
                if s<308 then
                  19541+82*(s-306)
                else
                  19705+83*(s-308)
            else
              if s<314 then
                if s<312 then
                  19871+83*(s-310)
                else
                  20037+84*(s-312)
              else
                if s<316 then
                  20205+84*(s-314)
                else
                  20373+85*(s-316)
          else
            if s<325 then
              if s<321 then
                20543+85*(s-318)
              else
                20799+86*(s-321)
            else
              if s<329 then
                21144+87*(s-325)
              else
                21493+88*(s-329)
        else
          if s<348 then
            if s<340 then
              if s<336 then
                21846+89*(s-333)
              else
                22113+90*(s-336)
            else
              if s<344 then
                22473+91*(s-340)
              else
                22837+92*(s-344)
          else
            if s<356 then
              if s<352 then
                23205+93*(s-348)
              else
                23577+94*(s-352)
            else
              if s<360 then
                23953+95*(s-356)
              else
                24333+96*(s-360)
    else
      if s<425 then
        if s<394 then
          if s<379 then
            if s<371 then
              if s<367 then
                24717+97*(s-364)
              else
                if s<369 then
                  25008+97*(s-367)
                else
                  25203+98*(s-369)
            else
              if s<375 then
                if s<373 then
                  25399+98*(s-371)
                else
                  25596+99*(s-373)
              else
                if s<377 then
                  25794+99*(s-375)
                else
                  25993+100*(s-377)
          else
            if s<386 then
              if s<382 then
                if s<380 then
                  26193
                else
                  26293+101*(s-380)
              else
                if s<384 then
                  26495+101*(s-382)
                else
                  26697+102*(s-384)
            else
              if s<390 then
                if s<388 then
                  26901+102*(s-386)
                else
                  27105+103*(s-388)
              else
                if s<392 then
                  27311+103*(s-390)
                else
                  27517+104*(s-392)
        else
          if s<409 then
            if s<401 then
              if s<397 then
                27725+104*(s-394)
              else
                28038+105*(s-397)
            else
              if s<405 then
                28459+106*(s-401)
              else
                28884+107*(s-405)
          else
            if s<417 then
              if s<413 then
                29313+108*(s-409)
              else
                29746+109*(s-413)
            else
              if s<421 then
                30183+110*(s-417)
              else
                30624+111*(s-421)
      else
        if s<455 then
          if s<440 then
            if s<432 then
              if s<428 then
                31069+112*(s-425)
              else
                31405+113*(s-428)
            else
              if s<436 then
                31857+114*(s-432)
              else
                32313+115*(s-436)
          else
            if s<447 then
              if s<443 then
                32773+116*(s-440)
              else
                if s<445 then
                  33121+116*(s-443)
                else
                  33354+117*(s-445)
            else
              if s<451 then
                if s<449 then
                  33588+117*(s-447)
                else
                  33823+118*(s-449)
              else
                if s<453 then
                  34059+118*(s-451)
                else
                  34296+119*(s-453)
        else
          if s<470 then
            if s<462 then
              if s<458 then
                if s<456 then
                  34534
                else
                  34653+120*(s-456)
              else
                if s<460 then
                  34893+120*(s-458)
                else
                  35133+121*(s-460)
            else
              if s<466 then
                if s<464 then
                  35375+121*(s-462)
                else
                  35617+122*(s-464)
              else
                if s<468 then
                  35861+122*(s-466)
                else
                  36105+123*(s-468)
          else
            if s<478 then
              if s<474 then
                if s<472 then
                  36351+123*(s-470)
                else
                  36597+124*(s-472)
              else
                if s<476 then
                  36845+124*(s-474)
                else
                  37093+125*(s-476)
            else
              if s<482 then
                if s<480 then
                  37343+125*(s-478)
                else
                  37593+126*(s-480)
              else
                if s<484 then
                  37845+126*(s-482)
                else
                  38097+127*(s-484)

private theorem slice_0 :
    FiniteBooleanRows.slice 486 32 (row 61 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 486 32 (row 61 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 486 32 (row 61 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 486 32 (row 61 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 486 32 (row 61 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 486 32 (row 61 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 486 32 (row 61 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 486 32 (row 61 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 486 32 (row 61 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 486 32 (row 61 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 486 32 (row 61 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 486 32 (row 61 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 486 32 (row 61 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 486 32 (row 61 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 486 32 (row 61 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 486 32 (row 61 values) 15=true := by decide +kernel

private theorem rows : (List.range (order 61+1)).all (row 61 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<16 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl
  · exact slice_0
  · exact slice_1
  · exact slice_2
  · exact slice_3
  · exact slice_4
  · exact slice_5
  · exact slice_6
  · exact slice_7
  · exact slice_8
  · exact slice_9
  · exact slice_10
  · exact slice_11
  · exact slice_12
  · exact slice_13
  · exact slice_14
  · exact slice_15

theorem profile : Nonempty (Profile 61) :=
  profile_from_rows 61 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData61
