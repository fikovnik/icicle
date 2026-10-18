#include <Arduino.h>
#include <SPI.h>
#include <Adafruit_GFX.h>
#include <Adafruit_ILI9341.h>

Adafruit_ILI9341 tft(D8, D0);

void setup() {
  Serial.begin(115200);
  delay(200);
  Serial.println("\nAdafruit ILI9341 test");
  tft.begin(1000000);
  tft.setRotation(1);
  tft.fillScreen(ILI9341_RED);
  delay(1000);
  tft.fillScreen(ILI9341_GREEN);
  delay(1000);
  tft.fillScreen(ILI9341_BLUE);
  tft.setTextColor(ILI9341_WHITE);
  tft.setTextSize(3);
  tft.setCursor(20, 100);
  tft.print("ILI9341 OK");
  Serial.println("done: the display must be blue with white text");
}

void loop() {}
